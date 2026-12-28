import Lean_Code.Dyadic.Transform.Interpolation

/-!
# The local dyadic transform estimate for Q6

Every participating conditional expectation commutes with the cell
restriction. Apply the global estimate to this restriction, then return
to the original representative inside the cell.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q6
open Q8

namespace Transform

private theorem cut_integral {p : ℝ} (hp : 0 < p) (c : Cell) (f : RealLp 1) :
    (∫ t, ‖cut (region_measurable c) f t‖^p ∂μI) = ∫ t in region c, ‖f t‖^p ∂μI := by
  rw [← integral_indicator (region_measurable c)]
  apply integral_congr_ae
  filter_upwards [cut_ae (region_measurable c) f] with t ht
  by_cases h : t ∈ region c
  · rw [ht, indicator_of_mem h, indicator_of_mem h]
  · rw [ht, indicator_of_notMem h, indicator_of_notMem h, norm_zero, Real.zero_rpow hp.ne']

private theorem localize {p C : ℝ} (hp : 0 < p) (c : Cell)
    (d : ℕ → ℝ) (s : Finset ℕ) (hs : ∀ i ∈ s, c.1 ≤ i)
    (x : RealLp 1) (hx : MemLp x (ENNReal.ofReal p) μI)
    (hb : ∀ f : I → ℝ, Measurable f → MemLp f (ENNReal.ofReal p) μI →
      (∫ t, ‖raw d s f t‖^p ∂μI) ≤ C * ∫ t, ‖f t‖^p ∂μI) :
    (∫ t in region c, ‖(∑ i ∈ s, d i • dyadic i x : RealLp 1) t‖ ^ p ∂μI) ≤
      C * (∫ t in region c, ‖x t‖ ^ p ∂μI) := by
  let y := cut (region_measurable c) x
  have hy : MemLp y (ENNReal.ofReal p) μI :=
    (hx.indicator (region_measurable c)).ae_eq (cut_ae _ _).symm
  have he : applyLp 1 d s y = cut (region_measurable c) (applyLp 1 d s x) := by
    unfold applyLp
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul]
    exact congrArg (d i • ·) (dyadic_cut c (hs i hi) x)
  have he' : (∫ t, ‖raw d s y t‖^p ∂μI) =
      (∫ t in region c, ‖applyLp 1 d s x t‖ ^ p ∂μI) := by
    rw [← cut_integral hp c, ← he]
    apply integral_congr_ae
    filter_upwards [applyLp_ae d s 1 y] with t ht
    rw [ht]
  exact he'.symm.trans_le ((hb y (Lp.stronglyMeasurable y).measurable hy).trans_eq
    (congrArg (C * ·) (cut_integral hp c x)))

end Transform

/-- The layer estimate over the full open range of interpolation exponents. -/
theorem local_transform (p : ℝ) (hp : 1 < p) (hp' : p < 2)
    (c : Cell) (d : ℕ → ℝ) (s : Finset ℕ) (hs : ∀ i ∈ s, c.1 ≤ i)
    (hd : ∀ k, |∑ i ∈ s with k ≤ i, d i| ≤ 1) (x : RealLp 1)
    (hx : MemLp x (ENNReal.ofReal p) μI) :
    (∫ t in region c, ‖(∑ i ∈ s, d i • dyadic i x : RealLp 1) t‖ ^ p) ≤
      p * (6 * (p-1)⁻¹ + 4 * (2-p)⁻¹) * (∫ t in region c, ‖x t‖ ^ p) :=
  Transform.localize (zero_lt_one.trans hp) c d s hs x hx (Transform.interpolate d s hd hp hp')

/-- Uniform local bound on the exponent interval used for Z. -/
theorem local_bound (p : ℝ) (hp : 5/4 ≤ p) (hp' : p ≤ 3/2)
    (c : Cell) (d : ℕ → ℝ) (s : Finset ℕ) (hs : ∀ i ∈ s, c.1 ≤ i)
    (hd : ∀ k, |∑ i ∈ s with k ≤ i, d i| ≤ 1) (x : RealLp 1)
    (hx : MemLp x (ENNReal.ofReal p) μI) :
    (∫ t in region c, ‖(∑ i ∈ s, d i • dyadic i x : RealLp 1) t‖ ^ p) ≤
      100 * (∫ t in region c, ‖x t‖ ^ p) :=
  (Transform.localize (by linarith : 0 < p) c d s hs x hx
    (Transform.global_bound d s hd hp hp')).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg (fun _ => by positivity)))

end BL.Q6
