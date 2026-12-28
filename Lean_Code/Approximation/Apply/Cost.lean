import Lean_Code.Approximation.Growth.Estimates

/-!
# Scalar costs of the binary levels

The factor 2 in the estimate of the primal vector compensates for using
the actual masses of the B sets in the weighted majorant. It cancels
exactly against the factor 1/2 in the dual bound.
-/

open Filter Topology
noncomputable section

namespace BL.A1.Apply

abbrev count (n : ℕ) := (Fintype.card (H n) : ℝ)

theorem card_rect (n : ℕ) :
    (Fintype.card (Rect n) : ℝ) = d (n+1) * 2 * count n := by
  simp only [Rect, Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, count]

theorem mass_product (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1 / (x*y) = (2/x) * (1/(2*y)) := by field_simp

private theorem cost_cancel (δ q L : ℝ) (hd : 0 < δ) (hq : 0 < q) :
    (δ * 2 * q) * (16 / δ * (Real.sqrt (1 / (2 * q)) / Real.sqrt δ) *
      (Real.sqrt (2 / q) * L)) = 32 * L * (Real.sqrt δ)⁻¹ := by
  have he : Real.sqrt (1/(2*q)) * Real.sqrt (2/q) = 1/q := by
    rw [← Real.sqrt_mul (by positivity), show 1 / (2 * q) * (2/q) = (1/q)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  calc
    _ = 32 * L * (Real.sqrt δ)⁻¹ *
        (q * (Real.sqrt (1/(2*q)) * Real.sqrt (2/q))) := by
      field_simp
      ring
    _ = _ := by rw [he, mul_one_div, div_self hq.ne', mul_one]

/-- Summability follows from the uniform asymmetric bounds even though
the number of rectangles varies with n. -/
theorem sum_cost (left right : ∀ n, Rect n → ℝ)
    (hleft : ∀ n j, 0 ≤ left n j) (hright : ∀ n j, 0 ≤ right n j)
    (L : ℝ)
    (hA : ∀ n j, left n j ≤ Real.sqrt (2 / count n) * L)
    (hB : ∀ n j, right n j ≤ (16 / d (n+1) : ℝ) *
      (Real.sqrt (1 / (2 * count n)) / Real.sqrt (d (n+1)))) :
    Summable (fun n => ∑ j, right n j * left n j) := by
  refine (summable_inv_sqrt_d.mul_left (32 * L)).of_nonneg_of_le
    (fun n => Finset.sum_nonneg (fun j _ => mul_nonneg (hright n j) (hleft n j))) ?_
  intro n
  let R := (16 / d (n+1) : ℝ) *
    (Real.sqrt (1 / (2 * count n)) / Real.sqrt (d (n+1)))
  let A := Real.sqrt (2 / count n) * L
  calc
    _ ≤ ∑ _j : Rect n, R * A := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (hB n j) (hA n j) (hleft n j) ((hright n j).trans (hB n j))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_rect]
      exact cost_cancel _ _ _ (d_real_pos _) (card_H_pos n)

/-- Square roots of the cell masses vanish with the level. -/
theorem cell_null :
    Tendsto (fun n => Real.sqrt (1 / (Fintype.card (Prefix n) : ℝ))) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def, Real.sqrt_zero] using
    (tendsto_inv_atTop_zero.comp card_prefix_atTop).sqrt

theorem prefix_mass (n : ℕ) : (∑ _p : Prefix n, 1 / (Fintype.card (Prefix n) : ℝ)) = 1 := by
  have h : (Fintype.card (Prefix n) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h]

end BL.A1.Apply
