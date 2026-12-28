import Lean_Code.Preduals.Coordinate.Defs
import Lean_Code.Core.Dual

/-! # The hypotheses on the selected coordinate -/

namespace BL.A3
open scoped BL

/-- A lattice embedding as an ideal, with control of weak-star closures
on uniformly bounded sets of each order test. -/
structure Selected (D : Coordinate) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (U : D.E →L[ℝ] StrongDual ℝ Y) (L : ℝ) : Prop where
  pos : 0 < L
  modulus : ∀ x, U |x| = |U x|
  lower : ∀ x, ‖x‖ ≤ L * ‖U x‖
  ideal : IsLatticeIdeal U.range
  bound : ∀ (h : D.H) (M a : ℝ), 0 ≤ M → 0 ≤ a →
    ∀ z ∈ closure ((fun x => StrongDual.toWeakDual (U x)) ''
      {x : D.E | ‖x‖ ≤ M ∧ D.p h x ≤ a}),
      ∃ x, StrongDual.toWeakDual (U x) = z ∧ D.p h x ≤ L * a

end BL.A3
