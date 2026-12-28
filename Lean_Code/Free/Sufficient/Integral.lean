import Mathlib

/-! # The real integral as a positive functional on L¹ -/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BL.F8
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The order on real L¹ is compatible with multiplication by nonnegative scalars. -/
instance l1PosSMulMono : PosSMulMono ℝ (Lp ℝ 1 μ) where
  smul_le_smul_of_nonneg_left := by
    intro c hc f g h
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c g, (Lp.coeFn_le f g).mpr h]
      with x hf hg hfg
    rw [hf, hg]
    exact mul_le_mul_of_nonneg_left hfg hc

/-- Integration on the real L¹ space of an arbitrary measure. -/
def integral (μ : Measure Ω) : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM

theorem integral_apply (x : Lp ℝ 1 μ) : integral μ x = ∫ t, x t ∂μ :=
  (L1.integral_eq x).symm.trans (L1.integral_eq_integral x)

@[simp] theorem integral_abs (x : Lp ℝ 1 μ) : integral μ |x| = ‖x‖ := by
  rw [integral_apply, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_abs x] with t ht
  exact ht.trans (Real.norm_eq_abs _).symm

theorem integral_mono (μ : Measure Ω) : Monotone (integral μ) := by
  intro f g h
  rw [integral_apply, integral_apply]
  exact integral_mono_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g)
    ((Lp.coeFn_le f g).mpr h)

theorem norm_integral_le_one (μ : Measure Ω) : ‖integral μ‖ ≤ 1 := by
  apply (integral μ).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, Real.norm_eq_abs, abs_le']
  constructor
  · exact (integral_mono μ (le_abs_self x)).trans_eq (integral_abs x)
  · rw [← map_neg]
    exact (integral_mono μ (neg_le_abs x)).trans_eq (integral_abs x)

end BL.F8
