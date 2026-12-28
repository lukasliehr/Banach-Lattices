import Lean_Code.Approximation.Apply.Levels
import Lean_Code.Approximation.Apply.Quantitative

/-!
# An explicit compact obstruction on the product

The n-th rectangular level here is the transition from n to n+1. The
guaranteed error is independent of the exponent and of the operator norm.
-/

open Filter Topology MeasureTheory Set
noncomputable section

namespace BL.A1.Apply

def rate (n : ℕ) := (d (n+1) : ℝ) ^ (-(1/4 : ℝ))
def scale (n : ℕ) := Real.sqrt (count n) * rate n
def initial := Real.sqrt (Fintype.card (Prefix 0) : ℝ)
def gap := (1 + 32 * ∑' n, rate n)⁻¹

theorem rate_pos (n : ℕ) : 0 < rate n :=
  Real.rpow_pos_of_pos (d_real_pos _) _

theorem scale_pos (n : ℕ) : 0 < scale n :=
  mul_pos (Real.sqrt_pos.mpr (card_H_pos n)) (rate_pos n)

theorem initial_pos : 0 < initial := by unfold initial; positivity

theorem rate_summable : Summable rate := by
  have hs : Summable (fun n : ℕ => ((2 : ℝ) ^ (-(1/4 : ℝ))) ^ n) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  apply ((summable_nat_add_iff 11).mpr hs).congr
  intro n
  rw [rate, d, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), show 10 + (n+1) = n+11 by omega,
    mul_comm]

theorem gap_pos : 0 < gap := by
  have : 0 ≤ ∑' n, rate n := tsum_nonneg (fun n => (rate_pos n).le)
  unfold gap
  positivity

private theorem rate_identity (n : ℕ) :
    rate n * rate n * Real.sqrt (d (n+1)) = 1 := by
  rw [rate, Real.sqrt_eq_rpow, ← Real.rpow_add (d_real_pos _), ← Real.rpow_add (d_real_pos _)]
  norm_num

private theorem cancel_scaled_cost (δ q r : ℝ) (hd : 0 < δ) (hq : 0 < q) (hr : 0 < r)
    (he : r * r * Real.sqrt δ = 1) :
    (δ * 2 * q) * (16 / δ * (Real.sqrt (1 / (2 * q)) / Real.sqrt δ) /
      (Real.sqrt q * r)) ≤ 32 * r := by
  have hu : Real.sqrt (1 / (2 * q)) ≤ 1 / Real.sqrt q := by
    calc
      _ ≤ Real.sqrt (1 / q) := Real.sqrt_le_sqrt
        (one_div_le_one_div_of_le hq (by linarith : q ≤ 2*q))
      _ = _ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hr' : 1 / (r * Real.sqrt δ) = r := by
    rw [div_eq_iff (by positivity), ← mul_assoc, he]
  calc
    _ ≤ (δ * 2 * q) * (16 / δ * ((1 / Real.sqrt q) / Real.sqrt δ) / (Real.sqrt q * r)) := by
      gcongr
    _ = 32 * (1 / (r * Real.sqrt δ)) := by
      field_simp
      rw [Real.sq_sqrt hq.le]
      ring
    _ = _ := by rw [hr']

variable (D : Weighted μ RectIndex) (C : ∀ n, Codes n)
    (hB : ∀ n j, D.B ⟨n,j⟩ = B C n j)
    (hw : ∀ n j, D.w ⟨n,j⟩ = Real.sqrt (d (n+1)))

include hB in
theorem scaled_left (n : ℕ) (j : Rect n) :
    ‖scale n • rectVec D C n j‖ ≤ (Real.sqrt 2 * D.bound) * rate n := by
  rw [norm_smul, Real.norm_of_nonneg (scale_pos n).le]
  refine (mul_le_mul_of_nonneg_left (norm_left D C hB n j) (scale_pos n).le).trans_eq ?_
  have hq : 0 < count n := card_H_pos n
  rw [scale, Real.sqrt_div (by norm_num)]
  field_simp

include hB hw in
theorem scaled_cost (n : ℕ) :
    ∑ j : Rect n, ‖rectForm D C n j‖ / scale n ≤ 32 * rate n := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => div_le_div_of_nonneg_right (norm_right D C hB hw n j) (scale_pos n).le)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_rect, scale]
  exact cancel_scaled_cost _ _ _ (d_real_pos _) (card_H_pos _) (rate_pos _) (rate_identity _)

theorem initial_cost : ∑ p, ‖cellForm D 0 p‖ / initial ≤ 1 := by
  rw [← prefix_mass 0]
  refine Finset.sum_le_sum (fun p _ => ?_)
  apply (div_le_div_of_nonneg_right (cell_norm D 0 p) initial_pos.le).trans_eq
  rw [initial, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div,
    ← sq, Real.sq_sqrt (by positivity)]

/-- The compact set consists of zero, the rescaled A indicators and the
rescaled cells of the initial partition. -/
def testSet : Set D.X :=
  insert 0 (range (fun q : RectIndex => scale q.1 • rectVec D C q.1 q.2)) ∪
    range (fun i => initial • cellVec D 0 i)

include hB hw in
theorem test (hmap : HasMetricApproximationProperty D.X) :
    IsCompact (testSet D C) ∧ testSet D C ⊆ Ici (0 : D.X) ∧
      ∀ S : D.X →L[ℝ] D.X, Monotone S → IsCompactOperator S →
        ∃ x ∈ testSet D C, gap ≤ ‖S x - x‖ := by
  have hr : Tendsto (fun n => (Real.sqrt 2 * D.bound) * rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using rate_summable.tendsto_atTop_zero.const_mul (Real.sqrt 2 * D.bound)
  have he := (levels D C hB hw).quantitative_test
    (compact_diagonal D C hB hw hmap) (positive_drop D C hB hw)
    (fun _ => initial) (fun n _ => scale n) (fun _ => initial_pos) (fun n _ => scale_pos n)
    hr (scaled_left D C hB) (initial_cost D) (rate_summable.mul_left 32) (scaled_cost D C hB hw)
  dsimp only at he
  rw [rate_summable.tsum_mul_left] at he
  exact he

end BL.A1.Apply
