import Lean_Code.Free.WLD.Closure

/-!
# Increments of a well-ordered chain

Keeping the projections as agreement relations allows us to project
inside arbitrary closed spans in one fixed ambient Banach space.
-/

open Set
noncomputable section

namespace BL.F8.Support

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Submodule ℝ X} {K : Set X} {ι : Type*} [LinearOrder ι]
    {A : ι → Set X} {T : Finset X → Set (Dual X)}

def prior (T : Finset X → Set (Dual X)) (A : ι → Set X) (i : ι) :=
  mark T (through A (Iio i))

def jump (T : Finset X → Set (Dual X)) (A : ι → Set X) (i : ι) : Submodule ℝ X :=
  Hull (A i) ⊓ ann (prior T A i)

/-- The limit step. Approximate a vector by an element of an earlier
range, where matching all tests gives a contraction estimate. -/
theorem through_limit (hm : Monotone A) (hn : ∀ i, Norms Z (A i) (mark T (A i)))
    {S : Set ι} {M : Submodule ℝ X} (hc : IsClosed (M : Set X))
    {x : X} (hx : x ∈ Hull (through A S))
    (h : ∀ i ∈ S, ∃ y ∈ Hull (A i), y ∈ M ∧ Agree (mark T (A i)) y x) : x ∈ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact hull_le hc (by simp [through]) hx
  have hx' : x ∈ closure (M : Set X) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp
      (show x ∈ closure (Submodule.span ℝ (through A S) : Set X) from hx)
      (ε / 2) (half_pos hε)
    obtain ⟨s, hs, hvs⟩ := Submodule.mem_span_finite_of_mem_span hv
    obtain ⟨i, hi, hsi⟩ := gather hm hne hs
    have hvi : v ∈ Hull (A i) := subset_closure (Submodule.span_mono hsi hvs)
    obtain ⟨y, hy, hym, he⟩ := h i hi
    have hu : dist v y ≤ dist x v := by
      rw [dist_comm v y, dist_eq_norm, dist_eq_norm]
      exact (hn i).norm _ ((Hull _).sub_mem hy hvi) _
        (agree_sub he (show Agree (mark T (A i)) v v from fun _ _ => rfl))
    exact ⟨y, hym, (dist_triangle x v y).trans_lt (by linarith)⟩
  rwa [hc.closure_eq] at hx'

variable [CompleteSpace X]

theorem Stage.project {A : Set X} {F : Set (Dual X)} (h : Stage Z K A F)
    {x : X} (hx : x ∈ Hull K) (hz : x ∈ Z) :
    ∃ y ∈ Hull A, y ∈ Z ∧ Agree F y x := by
  have hh (u : X) (hu : u ∈ K) : ∃ v ∈ Hull A, Agree F v u := by
    obtain ⟨v, _, hv, he⟩ := h.get u hu
    exact ⟨v, hv, he⟩
  obtain ⟨y, hy, he⟩ := lift h.norms.norm hh x hx
  exact ⟨y, hy, h.norms.sub y hy x hz he, he⟩

/-- At each step the old span and its increment together suffice. -/
theorem join [WellFoundedLT ι] (hm : Monotone A) (hk : ∀ i, A i ⊆ K)
    (hs : ∀ i, Stage Z K (A i) (mark T (A i)))
    (hp : ∀ i, Stage Z K (through A (Iio i)) (prior T A i))
    {M : Submodule ℝ X} (hc : IsClosed (M : Set X))
    (h : ∀ i, ∀ x ∈ jump T A i, x ∈ Z → x ∈ M) :
    ∀ x ∈ Hull (through A univ), x ∈ Z → x ∈ M := by
  have ht (S : Set ι) (hS : ∀ i ∈ S, ∀ y ∈ Hull (A i), y ∈ Z → y ∈ M)
      (x : X) (hx : x ∈ Hull (through A S)) (hz : x ∈ Z) : x ∈ M := by
    have hu : through A S ⊆ K := by
      intro y hy
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hy
      exact hk i hi
    refine through_limit hm (fun i => (hs i).norms) hc hx ?_
    intro i hi
    obtain ⟨y, hy, hyz, he⟩ := (hs i).project (mono hu hx) hz
    exact ⟨y, hy, hS i hi y hy hyz, he⟩
  apply ht
  intro i _
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro x hx hz
    obtain ⟨y, hy, hyz, he⟩ := (hp i).project (mono (hk i) hx) hz
    have hym := ht (Iio i) (fun j hj => ih j hj (mem_univ j)) y hy hyz
    have hj : x - y ∈ jump T A i := by
      refine ⟨(Hull _).sub_mem hx (mono (before_le hm i) hy), mem_ann.mpr ?_⟩
      intro f hf
      rw [map_sub, he f hf, sub_self]
    simpa using M.add_mem (h i _ hj (Z.sub_mem hz hyz)) hym

/-- Nonzero action on an increment is witnessed by a single generator
whose previous representative necessarily changes its value under f. -/
theorem detect {i : ι} (hp : Stage Z K (through A (Iio i)) (prior T A i))
    (f : Dual X) (hne : ∃ z ∈ jump T A i, f z ≠ 0) :
    ∃ x ∈ A i, ∀ y ∈ Hull (through A (Iio i)), Agree (prior T A i) y x → f y ≠ f x := by
  classical
  by_contra! h
  obtain ⟨z, ⟨hz, hz'⟩, hne⟩ := hne
  have hn : ∀ x ∈ Hull (through A (Iio i)), ∀ y, Agree (insert f (prior T A i)) x y →
      ‖x‖ ≤ ‖y‖ := fun x hx y he => hp.norms.norm x hx y (agree_mono (subset_insert _ _) he)
  have hl (x : X) (hx : x ∈ A i) :
      ∃ y ∈ Hull (through A (Iio i)), Agree (insert f (prior T A i)) y x := by
    obtain ⟨y, hy, he, hf⟩ := h x hx
    refine ⟨y, hy, ?_⟩
    intro g hg
    rcases hg with rfl | hg
    · exact hf
    · exact he g hg
  obtain ⟨y, hy, he⟩ := lift hn hl z hz
  have h0 := hp.norms.zero hy (mem_ann.mpr fun g hg =>
    (he g (Or.inr hg)).trans (mem_ann.mp hz' g hg))
  exact hne ((he f (Or.inl rfl)).symm.trans (by rw [h0, map_zero]))

theorem sparse_jumps (hk : ∀ i, A i ⊆ K) (hK : Sparse K)
    (hp : ∀ i, Stage Z K (through A (Iio i)) (prior T A i)) (f : Dual X) :
    {i | ∃ z ∈ jump T A i, f z ≠ 0}.Countable := by
  classical
  let S := {i | ∃ z ∈ jump T A i, f z ≠ 0}
  choose x hx hd using fun i : S => detect (hp i.val) f i.property
  have hprev (i : S) : x i ∉ through A (Iio i.val) :=
    fun hi => hd i _ (incl hi) (fun _ _ => rfl) rfl
  have hne (i : S) : f (x i) ≠ 0 := by
    have he : Agree (prior T A i.val) 0 (x i) :=
      fun g hg => (map_zero g).trans ((hp i.val).kill hK _ (hk _ (hx i)) (hprev i) g hg).symm
    exact fun h => hd i 0 (Hull _).zero_mem he ((map_zero f).trans h.symm)
  have hi : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hprev j (hij ▸ subset_through (A := A) (S := Iio j.val) h (hx i))).elim
    · exact Subtype.ext h
    · exact (hprev i (hij.symm ▸ subset_through (A := A) (S := Iio i.val) h (hx j))).elim
  have hc : (range x).Countable := by
    apply (hK f).mono
    rintro _ ⟨i, rfl⟩
    exact ⟨hk _ (hx i), hne i⟩
  let _ := hc.to_subtype
  have hi' : Function.Injective (fun i : S => (⟨x i, mem_range_self i⟩ : range x)) :=
    fun _ _ h => hi (congrArg Subtype.val h)
  exact Set.countable_coe_iff.mp hi'.countable

end BL.F8.Support
