import Lean_Code.Free.WLD.Tests

/-! # Countable requests for compatible projections -/

open Set TopologicalSpace
noncomputable section

namespace BL.F8.Support

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev weak (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := toWeakSpace ℝ X

def Good (K : Set X) : Prop := Sparse K ∨ IsCompact (weak X '' K)

theorem weak_closed {M : Submodule ℝ X} (hm : IsClosed (M : Set X)) :
    IsClosed (weak X '' (M : Set X)) := by
  rw [← closure_eq_iff_isClosed, ← M.convex.toWeakSpace_closure ℝ, hm.closure_eq]

theorem compact_part {K : Set X} (hk : IsCompact (weak X '' K)) (A : Set X) :
    IsCompact (weak X '' (K ∩ (Hull A : Set X))) := by
  rw [Set.image_inter (weak X).injective]
  exact hk.inter_right (weak_closed (closed A))

theorem good_part {K : Set X} (hk : Good K) (A : Set X) :
    Good (K ∩ (Hull A : Set X)) :=
  hk.imp (sparse_mono inter_subset_left) (fun h => compact_part h A)

theorem weak_eval (f : Dual X) :
    Continuous (fun w : WeakSpace ℝ X => f ((weak X).symm w)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ X).flip f

/-- Countably many tests on a weakly compact set are realized on the
part of the set inside the closed span of a countable subset. -/
private theorem compact_request {K : Set X} (hK : IsCompact (weak X '' K))
    {F : Set (Dual X)} (hF : F.Countable) :
    ∃ B : Set X, B ⊆ K ∧ B.Countable ∧
      ∀ x ∈ K, ∃ y ∈ K, y ∈ Hull B ∧ Agree F y x := by
  let _ := hF.to_subtype
  let ev (w : WeakSpace ℝ X) (f : F) := f.val ((weak X).symm w)
  have he : Continuous ev := continuous_pi fun f => weak_eval f.val
  let T := ev '' (weak X '' K)
  obtain ⟨D, hd, hc, hcl⟩ :=
    (IsSeparable.of_separableSpace T).exists_countable_dense_subset
  have pick (d : D) : ∃ x ∈ K, ev (weak X x) = d := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hd d.property
    exact ⟨x, hx, h⟩
  choose p hp heq using pick
  let _ := hc.to_subtype
  let B := range p
  have hb : B ⊆ K := by rintro _ ⟨d,rfl⟩; exact hp d
  refine ⟨B, hb, countable_range _, ?_⟩
  intro x hx
  have him : D ⊆ ev '' (weak X '' (K ∩ (Hull B : Set X))) := by
    intro d hd'
    let j : D := ⟨d,hd'⟩
    exact ⟨_, ⟨p j, ⟨hp j, incl (mem_range_self j)⟩, rfl⟩, heq j⟩
  have h := closure_minimal him ((compact_part hK B).image he).isClosed
    (hcl (mem_image_of_mem ev (mem_image_of_mem (weak X) hx)))
  obtain ⟨_, ⟨y, ⟨hy, hy'⟩, rfl⟩, he'⟩ := h
  exact ⟨y, hy, hy', fun f hf => congrFun he' ⟨f, hf⟩⟩

private theorem compact_lift {K A : Set X} (hK : IsCompact (weak X '' K))
    {F : Set (Dual X)} {x : X}
    (h : ∀ b : Finset (Dual X), (b : Set (Dual X)) ⊆ F →
      ∃ y ∈ K, y ∈ Hull A ∧ Agree b y x) :
    ∃ y ∈ K, y ∈ Hull A ∧ Agree F y x := by
  classical
  let E (f : F) := {w : WeakSpace ℝ X | f.val ((weak X).symm w) = f.val x}
  have hc (f : F) : IsClosed (E f) := isClosed_eq (weak_eval _) continuous_const
  have hi (u : Finset F) : (weak X '' (K ∩ (Hull A : Set X)) ∩ ⋂ f ∈ u, E f).Nonempty := by
    have hu : (↑(u.image Subtype.val) : Set (Dual X)) ⊆ F := by
      intro z hz
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hz
      exact f.property
    obtain ⟨y, hy, hya, he⟩ := h _ hu
    exact ⟨_, ⟨y, ⟨hy, hya⟩, rfl⟩, mem_iInter₂.mpr fun f hf =>
      he f.val (Finset.mem_image_of_mem _ hf)⟩
  obtain ⟨_, ⟨y, ⟨hy, hya⟩, rfl⟩, he⟩ :=
    (compact_part hK A).inter_iInter_nonempty E hc hi
  exact ⟨y, hy, hya, fun f hf => mem_iInter.mp he ⟨f, hf⟩⟩

def Stable (C : Finset X → Set X) (A : Set X) : Prop :=
  A.Nonempty → ∀ s : Finset X, (s : Set X) ⊆ A → C s ⊆ A

def mark (T : Finset X → Set (Dual X)) (A : Set X) : Set (Dual X) :=
  {f | A.Nonempty ∧ f ∈ tests T A}

theorem mark_mono {T : Finset X → Set (Dual X)} {A B : Set X} (h : A ⊆ B) :
    mark T A ⊆ mark T B :=
  fun _ hf => ⟨hf.1.mono h, tests_mono h hf.2⟩

structure Stage (Z : Submodule ℝ X) (K A : Set X) (F : Set (Dual X)) : Prop where
  norms : Norms Z A F
  get : ∀ x ∈ K, ∃ y ∈ K, y ∈ Hull A ∧ Agree F y x
  kill : Sparse K → ∀ x ∈ K, x ∉ A → ∀ f ∈ F, f x = 0

/-- One finitary closure rule works for every stage of a chain. -/
theorem requests (Z : Submodule ℝ X) (hZ : IsClosed (Z : Set X))
    {K : Set X} (hK : Good K) (h0 : 0 ∈ K) :
    ∃ (C : Finset X → Set X) (T : Finset X → Set (Dual X)),
      (∀ s, (C s).Countable) ∧ (∀ s, C s ⊆ K) ∧
      ∀ A : Set X, Stable C A → Stage Z K A (mark T A) := by
  classical
  obtain ⟨T, ht, hn⟩ := norming_tests Z hZ
  have hnorm (A : Set X) : Norms Z A (mark T A) := by
    rcases A.eq_empty_or_nonempty with rfl | ha
    · have hzero : Hull (∅ : Set X) ≤ ⊥ := hull_le (by simp) (empty_subset _)
      have hz (x : X) (hx : x ∈ Hull (∅ : Set X)) : x = 0 := hzero hx
      exact ⟨fun x hx y _ => by simp [hz x hx],
        fun x hx _ _ _ => by simp [hz x hx]⟩
    · simpa [mark, ha] using hn A
  by_cases hs : Sparse K
  · let C (s : Finset X) := ⋃ f ∈ tests T s, {x : X | x ∈ K ∧ f x ≠ 0}
    refine ⟨C, T, fun s => (tests_small ht s).biUnion fun f _ => hs f, ?_, ?_⟩
    · intro s x hx
      obtain ⟨_, _, h⟩ := mem_iUnion₂.mp hx
      exact h.1
    intro A ha
    have kill (x : X) (hx : x ∈ K) (hxa : x ∉ A) (f : Dual X) (hf : f ∈ mark T A) :
        f x = 0 := by
      obtain ⟨hne, s, hsub, hfs⟩ := hf
      by_contra hfx
      exact hxa (ha hne s hsub (mem_iUnion₂.mpr ⟨f, ⟨s, Subset.rfl, hfs⟩, hx, hfx⟩))
    refine ⟨hnorm _, ?_, fun _ => kill⟩
    intro x hx
    by_cases hxa : x ∈ A
    · exact ⟨x, hx, incl hxa, fun _ _ => rfl⟩
    · exact ⟨0, h0, (Hull A).zero_mem,
        fun f hf => (map_zero f).trans (kill x hx hxa f hf).symm⟩
  · have hk := hK.resolve_left hs
    choose C hc hcount hget using fun s => compact_request hk (tests_small ht s)
    refine ⟨C, T, hcount, hc, fun A ha => ⟨hnorm _, ?_, fun h => (hs h).elim⟩⟩
    intro x hx
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, h0, (Hull _).zero_mem, fun _ hf => (hf.1.ne_empty rfl).elim⟩
    apply compact_lift hk
    intro b hb
    obtain ⟨s, hsub, hbs⟩ := gather_tests (T := T) (A := A) b (fun f hf => (hb hf).2)
    obtain ⟨y, hy, hys, hyf⟩ := hget s x hx
    exact ⟨y, hy, mono (ha hne _ hsub) hys, agree_mono hbs hyf⟩

end BL.F8.Support
