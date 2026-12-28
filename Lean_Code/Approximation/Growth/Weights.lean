import Lean_Code.Approximation.Growth.Estimates

/-! # Summability of the weighted rectangle sizes -/

open Filter Topology MeasureTheory
namespace BL.A1
noncomputable section

/-- Total mass bound at level n, including both signs of each form. -/
def levelWeight (p : ℝ) (n : ℕ) : ℝ :=
  2 * (d (n+1) : ℝ) ^ (1 + p / 2) * (Fintype.card (H n) : ℝ) ^ (1 - p / 2)

theorem levelWeight_nonneg (p : ℝ) (n : ℕ) : 0 ≤ levelWeight p n := by
  unfold levelWeight
  positivity

private theorem next_weight (p : ℝ) (n : ℕ) :
    levelWeight p (n+1) =
      ((2 : ℝ) ^ (1+p/2) * (Fintype.card (H n) : ℝ) ^ (1-p/2)) * levelWeight p n := by
  unfold levelWeight
  rw [d_succ (n+1), Nat.cast_mul, Nat.cast_ofNat, card_H_succ, sq,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (d_real_pos _).le,
    Real.mul_rpow (card_H_pos _).le (card_H_pos _).le]
  ring

theorem summable_levelWeight (p : ℝ) (hp : 2 < p) : Summable (levelWeight p) := by
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < p/2 - 1)).comp
    card_H_atTop).const_mul ((2 : ℝ) ^ (1+p/2))
  rw [mul_zero] at ht
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with n hn
  rw [Real.norm_of_nonneg (levelWeight_nonneg _ _),
    Real.norm_of_nonneg (levelWeight_nonneg _ _), next_weight, ← neg_sub (p/2) 1]
  exact mul_le_mul_of_nonneg_right hn.le (levelWeight_nonneg _ _)

theorem rect_card_real (n : ℕ) :
    (Fintype.card (Rect n) : ℝ) =
      2 * (d (n+1) : ℝ) * (Fintype.card (H n) : ℝ) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

private lemma weight_identity (x q p : ℝ) (hx : 0 < x) (hq : 0 < q) :
    2 * x * q * (Real.sqrt x * Real.sqrt (1 / q)) ^ p =
      2 * x ^ (1+p/2) * q ^ (1-p/2) := by
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 / q), show 1 / 2 * p = p / 2 by ring,
    one_div q, Real.inv_rpow hq.le, Real.rpow_add hx, Real.rpow_sub hq,
    Real.rpow_one, Real.rpow_one]
  ring

theorem weight_identity_level (p : ℝ) (n : ℕ) :
    (Fintype.card (Rect n) : ℝ) *
      (Real.sqrt (d (n+1)) * Real.sqrt (1 / (Fintype.card (H n) : ℝ))) ^ p =
        levelWeight p n := by
  rw [rect_card_real]
  exact weight_identity _ _ _ (d_real_pos _) (card_H_pos _)

theorem summable_rectangles (p : ℝ) (hp : 2 < p) :
    Summable (fun i : RectIndex =>
      (Real.sqrt (d (i.1+1)) * Real.sqrt (1 / (Fintype.card (H i.1) : ℝ))) ^ p) := by
  apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
  refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  apply (summable_levelWeight p hp).congr
  intro n
  rw [tsum_fintype]
  change levelWeight p n = ∑ _j : Rect n,
    (Real.sqrt (d (n+1)) * Real.sqrt (1 / (Fintype.card (H n) : ℝ))) ^ p
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
    (weight_identity_level p n).symm

theorem summable_weights (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n)
    (hB : ∀ n j, μ.real (B C n j) ≤ 1 / (Fintype.card (H n) : ℝ)) :
    Summable (fun i : RectIndex =>
      (Real.sqrt (d (i.1+1)) * Real.sqrt (μ.real (B C i.1 i.2))) ^ p) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (summable_rectangles p hp)
  intro i
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hB _ _)) (Real.sqrt_nonneg _)) (by linarith)

end
end BL.A1
