import Lean_Code.Free.WLD.Basis

/-! # Countable tests on finite spans and their unions -/

open Set TopologicalSpace
noncomputable section

namespace BL.F8.Support

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Collect all tests requested by finite subsets. -/
def tests (T : Finset X → Set (Dual X)) (A : Set X) : Set (Dual X) :=
  {f | ∃ s : Finset X, (s : Set X) ⊆ A ∧ f ∈ T s}

theorem tests_mono {T : Finset X → Set (Dual X)} {A B : Set X} (h : A ⊆ B) :
    tests T A ⊆ tests T B := by
  rintro f ⟨s, hs, hf⟩
  exact ⟨s, hs.trans h, hf⟩

theorem tests_small {T : Finset X → Set (Dual X)} (hT : ∀ s, (T s).Countable)
    (s : Finset X) : (tests T s).Countable := by
  classical
  have hc : (⋃ t ∈ (s.powerset : Set (Finset X)), T t).Countable :=
    s.powerset.finite_toSet.countable.biUnion fun t _ => hT t
  apply hc.mono
  rintro f ⟨t, ht, hf⟩
  exact mem_iUnion₂.mpr ⟨t, Finset.mem_powerset.mpr ht, hf⟩

theorem gather_tests {T : Finset X → Set (Dual X)} {A : Set X}
    (b : Finset (Dual X)) (hb : (b : Set (Dual X)) ⊆ tests T A) :
    ∃ s : Finset X, (s : Set X) ⊆ A ∧ (b : Set (Dual X)) ⊆ tests T s := by
  classical
  induction b using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert f b _ ih =>
    obtain ⟨u, hu, hf⟩ := hb (Finset.mem_insert_self _ _)
    obtain ⟨s, hs, hbs⟩ := ih (fun _ hx => hb (Finset.mem_insert_of_mem hx))
    refine ⟨u ∪ s, by simpa using Set.union_subset hu hs, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff, Finset.coe_union]
    exact ⟨⟨u, subset_union_left, hf⟩, hbs.trans (tests_mono subset_union_right)⟩

/-- Countably many norming tests for each finite span suffice. We also
include tests norming the images in the quotient by Z. -/
theorem norming_tests (Z : Submodule ℝ X) (hZ : IsClosed (Z : Set X)) :
    ∃ T : Finset X → Set (Dual X), (∀ s, (T s).Countable) ∧
      ∀ A : Set X, Norms Z A (tests T A) := by
  let _ := hZ
  choose f hf hfn using fun x : X => exists_dual_vector'' ℝ x
  choose g hg hgn using fun x : X => exists_dual_vector'' ℝ (Z.mkQL x)
  choose S _ hSc hSd using fun s : Finset X =>
    (s.finite_toSet.countable.isSeparable.span (R := ℝ)).exists_countable_dense_subset
  let T (s : Finset X) := f '' S s ∪ (fun x => (g x).comp Z.mkQL) '' S s
  refine ⟨T, fun s => ((hSc s).image _).union ((hSc s).image _), ?_⟩
  intro A
  have aux (x : X) (hx : x ∈ Hull A) (y : X) (he : Agree (tests T A) x y) :
      ‖x‖ ≤ ‖y‖ ∧ ‖Z.mkQL x‖ ≤ ‖Z.mkQL y‖ := by
    let d := y - x
    let B := {z : X | ‖z‖ ≤ ‖z + d‖ ∧ ‖Z.mkQL z‖ ≤ ‖Z.mkQL (z + d)‖}
    have hB : IsClosed B :=
      (isClosed_le continuous_norm (continuous_id.add continuous_const).norm).inter
        (isClosed_le Z.mkQL.continuous.norm
          (Z.mkQL.continuous.comp (continuous_id.add continuous_const)).norm)
    have hmem : x ∈ B := by
      refine closure_minimal (s := (Submodule.span ℝ A : Set X)) ?_ hB hx
      intro z hz
      obtain ⟨s, hs, hzs⟩ := Submodule.mem_span_finite_of_mem_span hz
      refine closure_minimal ?_ hB (hSd s hzs)
      intro u hu
      have hh (l : Dual X) (hl : l ∈ T s) : l d = 0 := by
        have hxy := he l ⟨s, hs, hl⟩
        simp [d, hxy]
      have hfu : f u d = 0 := hh _ (Or.inl ⟨u, hu, rfl⟩)
      have hgu : g u (Z.mkQL d) = 0 := hh _ (Or.inr ⟨u, hu, rfl⟩)
      constructor
      · have hb := (f u).le_of_opNorm_le (hf u) (u + d)
        simpa [map_add, hfu, hfn] using hb
      · have hb := (g u).le_of_opNorm_le (hg u) (Z.mkQL (u + d))
        rw [map_add, map_add, hgu, add_zero, hgn] at hb
        simpa [map_add] using hb
    have hed : x + d = y := by unfold d; abel
    exact ⟨hmem.1.trans_eq (congrArg norm hed),
      hmem.2.trans_eq (congrArg (fun z => ‖Z.mkQL z‖) hed)⟩
  refine ⟨fun x hx y he => (aux x hx y he).1, ?_⟩
  intro x hx y hy he
  have h := (aux x hx y he).2
  have hz : Z.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hy
  rw [hz, norm_zero] at h
  exact (Submodule.Quotient.mk_eq_zero Z).mp (norm_le_zero_iff.mp h)

end BL.F8.Support
