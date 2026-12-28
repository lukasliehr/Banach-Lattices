import Lean_Code.Attainment.NoRetraction
import Lean_Code.Core.Projection
import Lean_Code.Free.Universal

/-! # R7. The lower bound one is not attained -/

namespace BL.R7

/-- The witness is fixed before the distortion or target lattice is chosen. -/
noncomputable def model := Classical.choice periodic_exists
abbrev ExampleSpace := model.frames.Space

theorem not_range (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] :
    ¬ IsContractiveRange ExampleSpace Y := by
  intro h
  obtain ⟨J,R,hJ,hR,hid⟩ := (contractive_range_iff _ _).mp h
  exact no_retraction model Y J R hJ hR hid

/-- A separable space isomorphic onto Banach lattices with distortions
tending to one. No contractive projection on a Banach lattice has range
linearly isometric to it. Its canonical free lattice embedding has left
inverses with norm infimum one and none of norm one. -/
theorem main.{v} :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      TopologicalSpace.SeparableSpace E ∧ Almost E ∧
      (∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
        ¬ IsContractiveRange E Y) ∧
      (leftInverseNorms E).Nonempty ∧ sInf (leftInverseNorms E) = 1 ∧
      1 ∉ leftInverseNorms E := by
  have ht : Almost ExampleSpace := model.frames.tail
  obtain ⟨c,hc,_⟩ := leftInverseNorms_approx ht 1 one_pos
  exact ⟨ExampleSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    ht, not_range, ⟨c,hc⟩, free_nonattainment ht (no_retraction model)⟩

end BL.R7

