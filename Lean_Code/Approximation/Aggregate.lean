import Lean_Code.Approximation.Aggregate.Current

/-!
# Combining the estimates on all levels

Compare the scalar tuple of output norms coordinatewise with the input
tuple, the current error array and the future part of the majorant.
The triangle inequality in the scalar ℓp space gives a uniform bound.
-/

open MeasureTheory
noncomputable section

namespace BL.A1
open BL.A1.Aggregate
open Weighted (cut)

theorem aggregate (D : Weighted μ RectIndex) (n : ℕ) (x y : D.X)
    (h0 : ‖D.ι y‖ ≤ ‖D.ι x‖)
    (hw : ∀ (m : ℕ) (j : Rect m), D.w ⟨m,j⟩ = Real.sqrt (d (m+1)))
    (hprev : ∀ m < n, ∀ j : Rect m, ‖cut μ (D.meas ⟨m,j⟩) (D.ι y)‖ ≤
      ‖cut μ (D.meas ⟨m,j⟩) (D.ι x)‖)
    (hnext : ∀ m > n, ∀ j : Rect m, ‖cut μ (D.meas ⟨m,j⟩) (D.ι y)‖ ≤
      Real.sqrt (μ.real (D.B ⟨m,j⟩)) * ‖D.ι x‖)
    (hnow : ∀ t : Label n, ∃ e : H n → ℝ, (∀ u, 0 ≤ e u) ∧
      (∑ u, e u ^ 2) ≤ (64 / (d (n+1) : ℝ)) ^ 2 * ‖D.ι x‖ ^ 2 ∧
      ∀ u, ‖cut μ (D.meas ⟨n,(t,u)⟩) (D.ι y)‖ ≤
        ‖cut μ (D.meas ⟨n,(t,u)⟩) (D.ι x)‖ + e u) :
    ‖y‖ ≤ scale D n * ‖x‖ := by
  choose e he hs hcut using hnow
  have h : ‖y.val‖ ≤ ‖lp.toNorm x.val + current D n e + ‖D.ι x‖ • future D n‖ := by
    apply lp.norm_mono D.exponent_ne_zero
    intro o
    refine le_trans ?_ (Real.le_norm_self _)
    change ‖y.val o‖ ≤ ‖x.val o‖ + current D n e o + ‖D.ι x‖ * future D n o
    cases o with
    | none =>
      rw [current_none, future_none, mul_zero, add_zero, add_zero]
      exact h0
    | some i =>
      obtain ⟨m,j⟩ := i
      rw [D.norm_coord, D.norm_coord, future_some]
      rcases lt_trichotomy m n with hmn | hmn | hmn
      · rw [if_pos hmn.le, current_other _ _ _ hmn.ne, mul_zero, add_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (hprev m hmn j) (D.pos _).le
      · subst m
        rw [if_pos le_rfl, current_here, mul_zero, add_zero, ← hw n j, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hcut j.1 j.2) (D.pos _).le
      · rw [if_neg hmn.not_ge, current_other _ _ _ hmn.ne', add_zero]
        refine (mul_le_mul_of_nonneg_left (hnext m hmn j) (D.pos _).le).trans ?_
        rw [← mul_assoc, mul_comm _ ‖D.ι x‖]
        exact le_add_of_nonneg_left (mul_nonneg (D.pos _).le (norm_nonneg _))
  calc
    ‖y‖ ≤ ‖lp.toNorm x.val + current D n e + ‖D.ι x‖ • future D n‖ := h
    _ ≤ ‖lp.toNorm x.val‖ + ‖current D n e‖ + ‖‖D.ι x‖ • future D n‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖x‖ + cost D n * ‖x‖ + ‖x‖ * ‖future D n‖ := by
      rw [lp.norm_toNorm, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      refine add_le_add (add_le_add le_rfl ?_) ?_
      · exact (current_bound D n e he x hs).trans
          (mul_le_mul_of_nonneg_left (D.norm_ι_le x) (cost_nonneg D n))
      · exact mul_le_mul_of_nonneg_right (D.norm_ι_le x) (norm_nonneg _)
    _ = scale D n * ‖x‖ := by unfold scale; ring

end BL.A1
end
