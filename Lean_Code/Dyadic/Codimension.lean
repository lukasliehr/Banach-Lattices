import Lean_Code.Core.Band.Defs

/-! # A finite-dimensional complement would supply a lattice atom -/

namespace BL.Q3

universe v
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def AllAtomless (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
    (X ≃L[ℝ] Y) → ∀ y : Y, ¬IsLatticeAtom y

def NoFiniteCodim (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ W : Submodule ℝ X, IsClosed (W : Set X) → W ≠ ⊤ → FiniteDimensional ℝ (X ⧸ W) →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
      ¬ Nonempty (W ≃L[ℝ] Y)

section
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

omit [NormedSpace ℝ Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] in
private theorem solid_product (d : ℕ) : HasSolidNorm (Y × (Fin d → ℝ)) := by
  constructor
  intro x y h
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le_max (norm_le_norm_of_abs_le_abs h.1)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (show ‖x.2 i‖ ≤ ‖y.2 i‖ from norm_le_norm_of_abs_le_abs (h.2 i)).trans
      (norm_le_pi_norm _ i)

omit [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
private theorem line_atom {d : ℕ} (i : Fin d) :
    IsLatticeAtom ((0, Pi.single i 1) : Y × (Fin d → ℝ)) := by
  constructor
  · refine lt_of_le_of_ne ⟨le_rfl,Pi.single_nonneg.mpr zero_le_one⟩ ?_
    intro h
    simpa using congrFun (congrArg Prod.snd h) i
  · intro z hz h
    refine ⟨z.2 i, hz.2 i, ?_, ?_⟩
    · simpa using h.2 i
    · apply Prod.ext
      · exact (le_antisymm h.1 hz.1).trans (by simp)
      · funext j
        by_cases he : j = i
        · subst j; simp
        · have hj : z.2 j ≤ 0 := by simpa [he] using h.2 j
          simp [he,le_antisymm hj (hz.2 j)]

end

theorem finite_codim [CompleteSpace X] (h : AllAtomless.{v} X) :
    NoFiniteCodim.{v} X := by
  intro W hc hw hd Y _ _ _ _ _ _ _ e
  obtain ⟨U⟩ := e
  obtain ⟨F,hF⟩ := W.exists_isCompl
  let L := W.quotientEquivOfIsCompl F hF
  let : FiniteDimensional ℝ F := L.finiteDimensional
  let : CompleteSpace W := hc.completeSpace_coe
  let : Nontrivial (X ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hw
  let : Nontrivial F := L.injective.nontrivial
  let d := Module.finrank ℝ F
  let V : F ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let S := (W.prodEquivOfIsCompl F hF).toContinuousLinearEquivOfContinuous (by
    change Continuous fun z : W × F => (z.1 : X) + (z.2 : X)
    fun_prop)
  let : HasSolidNorm (Y × (Fin d → ℝ)) := solid_product d
  exact h _ (S.symm.trans (U.prodCongr V)) _ (line_atom ⟨0,Module.finrank_pos⟩)

end BL.Q3
