import Lean_Code.Free.WLD.Tests

/-!
# Detecting countable supports using a total family

Given a WLD space and a norm-bounded family of functionals separating
its points, every functional vanishes wherever a suitable countable
subfamily vanishes. We localize in the WLD space itself. This will let
us use scalar evaluations on the free lattice.
-/

open Set TopologicalSpace

namespace BL.F8
namespace Localize

open BL.F8.Support
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At each point one test suffices to within a factor two. No attainment
of a supremum is required. -/
private theorem select_test (V : Set (Dual X)) (hne : V.Nonempty)
    (hb : ∀ g ∈ V, ‖g‖ ≤ 1) (x : X) :
    ∃ g ∈ V, ∀ h ∈ V, ‖h x‖ ≤ 2 * ‖g x‖ := by
  let S := (fun g : Dual X => ‖g x‖) '' V
  have hs : S.Nonempty := hne.image _
  have hbd : BddAbove S := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    simpa using g.le_of_opNorm_le (hb g hg) x
  have hle (h : Dual X) (hh : h ∈ V) : ‖h x‖ ≤ sSup S :=
    le_csSup hbd ⟨h,hh,rfl⟩
  rcases le_or_gt (sSup S) 0 with hz | hp
  · obtain ⟨g,hg⟩ := hne
    exact ⟨g,hg,fun h hh => (hle h hh).trans (hz.trans (by positivity))⟩
  obtain ⟨_, ⟨g,hg,rfl⟩, hgh⟩ := exists_lt_of_lt_csSup hs (half_lt_self hp)
  refine ⟨g,hg,?_⟩
  intro h hh
  exact (hle h hh).trans (by linarith)

/-- Restrict the family to countably many tests on each finite linear span.
For any collection of generators these tests detect the common kernel on
the entire closed span. -/
private theorem separating_tests (V : Set (Dual X)) (hne : V.Nonempty)
    (hb : ∀ g ∈ V, ‖g‖ ≤ 1) :
    ∃ U : Finset X → Set (Dual X), (∀ s, (U s).Countable) ∧ (∀ s, U s ⊆ V) ∧
      ∀ A : Set X, ∀ x ∈ Hull A, (∀ g ∈ tests U A, g x = 0) → ∀ g ∈ V, g x = 0 := by
  choose g hmem htest using select_test V hne hb
  choose S _ hSc hSd using fun s : Finset X =>
    (s.finite_toSet.countable.isSeparable.span (R := ℝ)).exists_countable_dense_subset
  let U (s : Finset X) := g '' S s
  refine ⟨U, fun s => (hSc s).image _, fun s => ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hmem x
  intro A x hx hz v hv
  let C := {z : X | ‖v z‖ ≤ 2 * ‖z-x‖}
  have hC : IsClosed C := isClosed_le v.continuous.norm
    (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hc : x ∈ C := by
    refine closure_minimal (s := (Submodule.span ℝ A : Set X)) ?_ hC hx
    intro z h
    obtain ⟨s,hs,hzs⟩ := Submodule.mem_span_finite_of_mem_span h
    refine closure_minimal ?_ hC (hSd s hzs)
    intro w hw
    have hg : g w x = 0 := hz _ ⟨s,hs,w,hw,rfl⟩
    have hgw := (g w).le_of_opNorm_le (hb _ (hmem w)) (w-x)
    rw [map_sub, hg, sub_zero, one_mul] at hgw
    exact (htest w v hv).trans (mul_le_mul_of_nonneg_left hgw (by norm_num))
  change ‖v x‖ ≤ 2 * ‖x-x‖ at hc
  exact norm_le_zero_iff.mp (by simpa using hc)

private lemma tests_countable {T : Finset X → Set (Dual X)} (hT : ∀ s, (T s).Countable)
    {A : Set X} (hA : A.Countable) : (tests T A).Countable := by
  have hf : {s : Finset X | (s : Set X) ⊆ A}.Countable := by
    apply ((countable_ofPred_finite_subset hA).preimage
      (Finset.coe_injective (α := X))).mono
    exact fun s hs => ⟨s.finite_toSet, hs⟩
  apply (hf.biUnion (t := fun s _ => T s) (fun s _ => hT s)).mono
  rintro f ⟨s,hs,hf⟩
  exact mem_iUnion₂.mpr ⟨s,hs,hf⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma finite_stage (A : ℕ → Set X) (ha : Monotone A) (s : Finset X)
    (hs : (s : Set X) ⊆ ⋃ n, A n) : ∃ n, (s : Set X) ⊆ A n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp (hs (Finset.mem_insert_self _ _))
    obtain ⟨m,hm⟩ := ih (fun _ h => hs (Finset.mem_insert_of_mem h))
    refine ⟨max n m, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨ha (le_max_left _ _) hx, hm.trans (ha (le_max_right _ _))⟩

/-- Countable closure under the supports of tests on finite subsets. -/
private theorem close_supports {D : Set X} (hd : Sparse D)
    {T : Finset X → Set (Dual X)} (hT : ∀ s, (T s).Countable) :
    ∃ A : Set X, A.Countable ∧ ∀ x ∈ D, x ∉ A → ∀ g ∈ tests T A, g x = 0 := by
  let next (A : Set X) := A ∪ ⋃ g ∈ tests T A, {x : X | x ∈ D ∧ g x ≠ 0}
  let A : ℕ → Set X := Nat.rec ∅ (fun _ a => next a)
  have hsucc (n : ℕ) : A (n+1) = next (A n) := rfl
  have hm : Monotone A := monotone_nat_of_le_succ (fun n => subset_union_left)
  have hc : ∀ n, (A n).Countable := by
    intro n
    induction n with
    | zero => exact countable_empty
    | succ n ih =>
      rw [hsucc]
      exact ih.union ((tests_countable hT ih).biUnion fun g _ => hd g)
  refine ⟨⋃ n, A n, countable_iUnion hc, ?_⟩
  rintro x hx hxa g ⟨s,hs,hg⟩
  obtain ⟨n,hn⟩ := finite_stage A hm s hs
  by_contra hne
  apply hxa
  refine mem_iUnion.mpr ⟨n+1, ?_⟩
  rw [hsucc]
  exact Or.inr (mem_iUnion₂.mpr ⟨g, ⟨s,hn,hg⟩, hx, hne⟩)


variable [CompleteSpace X]

/-- Every functional on a WLD space is detected by countably many members
of any contractive family separating points. -/
theorem supportedByCountable (hX : WLD X) (V : Set (Dual X)) (hne : V.Nonempty)
    (hb : ∀ g ∈ V, ‖g‖ ≤ 1) (htotal : ∀ x : X, (∀ g ∈ V, g x = 0) → x = 0)
    (f : Dual X) :
    ∃ B : Set (Dual X), B ⊆ V ∧ B.Countable ∧ ∀ x : X, (∀ g ∈ B, g x = 0) → f x = 0 := by
  obtain ⟨D, _, hd, hD⟩ := hX
  obtain ⟨T, hTc, hT⟩ :=
    norming_tests (⊤ : Submodule ℝ X) (by simp)
  obtain ⟨U, hUc, hUV, hU⟩ := separating_tests V hne hb
  let R (s : Finset X) := insert f (T s ∪ U s)
  have hc : ∀ s, (R s).Countable := fun s => ((hTc s).union (hUc s)).insert _
  obtain ⟨A,hA,hout⟩ := close_supports hD hc
  have hnorm (x : X) (hx : x ∈ Hull A) (y : X) (he : Agree (tests R A) x y) :
      ‖x‖ ≤ ‖y‖ := by
    refine (hT A).norm x hx y (agree_mono ?_ he)
    rintro g ⟨s,hs,hg⟩
    exact ⟨s,hs, Or.inr (Or.inl hg)⟩
  have hpoints (x : X) (hx : x ∈ D) : ∃ y ∈ Hull A, Agree (tests R A) y x := by
    by_cases hm : x ∈ A
    · exact ⟨x, incl hm, fun _ _ => rfl⟩
    · exact ⟨0, (Hull A).zero_mem, fun g hg => (map_zero g).trans (hout x hx hm g hg).symm⟩
  refine ⟨tests U A, ?_, tests_countable hUc hA, ?_⟩
  · rintro g ⟨s,_,hg⟩
    exact hUV s hg
  intro x hx
  obtain ⟨y,hy,he⟩ := Support.lift hnorm hpoints x (hd x)
  have hy0 : y = 0 := by
    refine htotal y (hU A y hy ?_)
    rintro g ⟨s,hs,hg⟩
    exact (he g ⟨s,hs, Or.inr (Or.inr hg)⟩).trans (hx g ⟨s,hs,hg⟩)
  have heq := he f ⟨∅, by simp, Or.inl rfl⟩
  rw [← heq, hy0, map_zero]

end
end Localize
end BL.F8
