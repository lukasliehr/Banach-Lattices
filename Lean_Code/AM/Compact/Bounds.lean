import Lean_Code.AM.Compact.Algebra

/-! # Norm estimates for sampling and reconstruction on the circle -/

open Finset
noncomputable section

namespace BL.Q5.Circular

theorem norm_J : ‖LinearMap.toContinuousLinearMap J‖ ≤ Real.sqrt 2 := by
  apply (LinearMap.toContinuousLinearMap J).opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  change ‖J x r‖ ≤ _
  rw [J_apply, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs,
    ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
  have he (i : Fin 2) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    have hu := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hu
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr hu
  calc
    _ ≤ (x 0 ^ 2 + x 1 ^ 2) * (u r 0 ^ 2 + u r 1 ^ 2) := by
      nlinarith [sq_nonneg (x 0 * u r 1 - x 1 * u r 0)]
    _ ≤ _ := by rw [u_sq]; linarith [he 0, he 1]

theorem norm_B : ‖LinearMap.toContinuousLinearMap B‖ ≤ 2 := by
  apply (LinearMap.toContinuousLinearMap B).opNorm_le_bound (by norm_num)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖B f i‖ ≤ _
  rw [B_apply, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  calc
    _ ≤ ∑ r, |f r * u r i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : G, ‖f‖ := by
      apply sum_le_sum
      intro r _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ i).trans
        (norm_u_le r))).trans (norm_le_pi_norm f r)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card G = 16 from ZMod.card 16]
      norm_num
      ring

end BL.Q5.Circular
