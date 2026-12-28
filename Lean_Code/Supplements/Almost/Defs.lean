import Lean_Code.AM.Cubes.Defs

/-! # A uniformly equivalent norm realized by a complemented isometric embedding -/

namespace BL.Q1.Almost

/-- The two pairs of maps control the change of norm on the source
and the projection onto its isometric copy in a Banach lattice. -/
def Block (a : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
    (_ : Lattice Y) (_ : IsOrderedAddMonoid Y) (_ : PosSMulMono ℝ Y) (_ : HasSolidNorm Y),
    ApproxCubes E ∧
    (∃ (T : X →L[ℝ] E) (R : E →L[ℝ] X), ‖T‖ ≤ Real.sqrt 2 ∧ ‖R‖ ≤ a⁻¹ ∧
      ∀ x, R (T x) = x) ∧
    ∃ (J : E →L[ℝ] Y) (B : Y →L[ℝ] E), (∀ x, ‖J x‖ = ‖x‖) ∧ ‖B‖ ≤ 1+a ∧
      ∀ x, B (J x) = x

end BL.Q1.Almost
