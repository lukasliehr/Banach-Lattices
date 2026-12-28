import Mathlib

/-! # The hypotheses for almost contractive complementation -/

namespace BL.R7

/-- Linear isomorphisms onto real Banach lattices with distortion
arbitrarily close to one. -/
def Almost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : Lattice Y) (_ : IsOrderedAddMonoid Y) (_ : PosSMulMono ℝ Y) (_ : HasSolidNorm Y)
      (T : E ≃L[ℝ] Y),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ 1 + ε

/-- No pair of contractions through a real Banach lattice in the stated
universe retracts the identity on the space. -/
def NoRetraction.{v} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (J : E →L[ℝ] Y) (R : Y →L[ℝ] E), ‖J‖ ≤ 1 → ‖R‖ ≤ 1 →
    (∀ x, R (J x) = x) → False

end BL.R7
