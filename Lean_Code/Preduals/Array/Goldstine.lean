import Mathlib

/-! # Weak-star density of restricted evaluations on a closed ball -/

open Metric Set
noncomputable section
namespace BL.A3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (e : G →ₗᵢ[ℝ] StrongDual ℝ X)

def evaluation : X →ₗ[ℝ] StrongDual ℝ G where
  toFun x := (NormedSpace.inclusionInDoubleDual ℝ X x).comp e.toContinuousLinearMap
  map_add' x y := by ext g; exact map_add (e g) _ _
  map_smul' c x := by ext g; exact map_smul (e g) _ _

theorem evaluation_le (x : X) : ‖evaluation e x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  rw [mul_comm]
  change ‖(e g) x‖ ≤ _
  simpa only [e.norm_map] using (e g).le_opNorm x

def weakEval : X →ₗ[ℝ] WeakDual ℝ G := StrongDual.toWeakDual.toLinearMap.comp (evaluation e)

theorem ball_dense (f : StrongDual ℝ G) :
    StrongDual.toWeakDual f ∈ closure (weakEval e '' closedBall (0 : X) ‖f‖) := by
  let : LocallyConvexSpace ℝ (WeakDual ℝ G) := (WeakDual.withSeminorms ℝ G).toLocallyConvexSpace
  by_contra he
  obtain ⟨l,t,hl,ht⟩ := geometric_hahn_banach_point_closed
    ((convex_closedBall (0 : X) ‖f‖).linear_image (weakEval e)).closure isClosed_closure he
  obtain ⟨g,rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ G) l
  change f g < t at hl
  have hh (x : X) (hx : ‖x‖ ≤ ‖f‖) : t < (e g) x :=
    ht (weakEval e x) (subset_closure ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩)
  have ht0 : t < 0 := by simpa using hh 0 (by simp)
  have hnorm : ‖‖f‖ • (e g)‖ ≤ -t := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) ?_
    intro x hx
    have hu := hh (‖f‖ • x) (by simp [norm_smul,hx])
    have hv := hh (-(‖f‖ • x)) (by simp [norm_smul,hx])
    rw [map_neg] at hv
    rw [Real.norm_eq_abs, smul_apply, ← map_smul, abs_le]
    constructor <;> linarith
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg f), e.norm_map] at hnorm
  have hb : |f g| ≤ -t := by
    rw [← Real.norm_eq_abs]
    exact (f.le_opNorm g).trans hnorm
  linarith [(abs_le.mp hb).1]

end BL.A3

