import Lean_Code.Core.Order
import Lean_Code.AM.Cubes.Defs
import Lean_Code.AM.Sum.Defs

/-! # Public notions for the AM-space obstruction -/

namespace BL.Q1

/-- The factor cost is the product of the operator norms, with no
assumption that the maps preserve order. -/
def CostLower.{w} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) : Prop :=
  ∀ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
    IsAMSpace Y → ∀ (T : E →L[ℝ] Y) (R : Y →L[ℝ] E), (∀ x, R (T x) = x) →
      Real.sqrt N / (4 * Real.sqrt 2 * (1 + Real.sqrt 2)) ≤ ‖T‖ * ‖R‖

/-- The order on the target of an excluded factorization may be completely
unrelated to any order on the source. -/
def ExcludesAM.{v} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
    IsAMSpace Y → ¬ IsComplementedIn E Y

end BL.Q1
