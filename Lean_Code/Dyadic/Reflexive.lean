import Lean_Code.Dyadic.Reflexive.Basics
import Lean_Code.Dyadic.Reflexive.NullTest
import Lean_Code.Dyadic.Reflexive.Tail
import Lean_Code.Dyadic.Reflexive.Truncation
import Lean_Code.Dyadic.Reflexive.Order

/-!
# An order criterion for reflexivity

The part of a positive bidual vector in the principal band of the embedded
unit lifts by bounded truncation. Uniform tail control and the weak
convergence test eliminate its complementary part.
-/

open Filter Topology
open scoped BL

namespace BL.Q8
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Every bidual vector lifts to X under the four order hypotheses. -/
theorem reflexive {w : X} {φ : Dual X} (hw : 0 ≤ w) (hφ : 0 ≤ φ)
    (h₁ : IntervalLift w) (h₂ : NullTest φ) (h₃ : SubsumNull X) (h₄ : UniformTail w φ) :
    Reflexive X := by
  let P := principalProj dual_complete (incl X w)
  have hp : IsBandProjection P := principalProj_is _ _
  have hpos (ξ : Bidual X) (hξ : 0 ≤ ξ) : ∃ x : X, incl X x = ξ := by
    obtain ⟨x, hx⟩ := h₁.principal hw h₃ ξ hξ
    have hu : 0 ≤ ξ - P ξ := sub_nonneg.mpr (hp.le hξ)
    have hd : DisjointVec (ξ - P ξ) (incl X w) := by
      apply (principalProj_zero_iff dual_complete _ _).mp
      change P (ξ - P ξ) = 0
      rw [map_sub, hp.idem, sub_self]
    have hz := h₂.eq_zero hφ hu (h₄.disjoint_vanishes hw hφ hu hd)
    exact ⟨x, hx.trans (sub_eq_zero.mp hz).symm⟩
  intro ξ
  obtain ⟨x, hx⟩ := hpos _ (posPart_nonneg ξ)
  obtain ⟨y, hy⟩ := hpos _ (negPart_nonneg ξ)
  exact ⟨x-y, by rw [map_sub, hx, hy, posPart_sub_negPart]⟩

end BL.Q8
