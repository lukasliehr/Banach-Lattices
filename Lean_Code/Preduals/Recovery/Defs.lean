import Lean_Code.Preduals.Atoms.Defs
import Lean_Code.Core.Band

/-! # The estimates available before recovering the lattice order -/

namespace BL.A3
open scoped BL

/-- A coordinate embedding whose transported band projections and
weak-star closures are controlled by all the coordinate tests. -/
structure Controlled (D : Coordinate) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (A : D.E →L[ℝ] StrongDual ℝ Y) (L : ℝ) : Prop where
  pos : 0 < L
  lower : ∀ x, ‖x‖ ≤ L * ‖A x‖
  proj : ∀ P : StrongDual ℝ Y →L[ℝ] StrongDual ℝ Y, IsBandProjection P → ∀ x,
    ∃ y, A y = P (A x) ∧ ∀ h, D.p h y ≤ L * D.p h x
  bound : ∀ (h : D.H) (M a : ℝ), 0 ≤ M → 0 ≤ a →
    ∀ z ∈ closure ((fun x => StrongDual.toWeakDual (A x)) ''
      {x : D.E | ‖x‖ ≤ M ∧ D.p h x ≤ a}),
      ∃ x, StrongDual.toWeakDual (A x) = z ∧ D.p h x ≤ L * a

end BL.A3
