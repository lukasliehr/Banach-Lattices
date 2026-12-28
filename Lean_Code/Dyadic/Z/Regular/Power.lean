import Lean_Code.Dyadic.Z.Defs

/-!
# From a higher power bound and L¹ convergence to a lower power limit

Below a fixed cutoff R we estimate the p-th power by R^(p-1) times
the first power. Above R the multiplier R^(-(q-p)) makes the contribution
from a bounded q-th moment uniformly small.
-/

open Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section

namespace BL.Q6
open BL.Q8

theorem global_power_eq (k : ℕ) (x : IntegrableSpace) :
    (∫ t, ‖x t‖ ^ power k ∂μI) = Real.sqrt (levelEnergy (power k) x 0) ^ power k := by
  have hn : 0 ≤ ∫ t, ‖x t‖ ^ power k ∂μI := integral_nonneg (fun _ => by positivity)
  have he : levelEnergy (power k) x 0 =
      ((∫ t, ‖x t‖ ^ power k ∂μI) ^ (1 / power k)) ^ 2 := by
    simp [levelEnergy,localMass,Node,region_root,mesh]
  rw [he,Real.sqrt_sq (Real.rpow_nonneg hn _),one_div,Real.rpow_inv_rpow hn (power_pos _).ne']

theorem global_power (k : ℕ) {x : IntegrableSpace} (_hx : HasPower (power k) x) :
    (∫ t, ‖x t‖ ^ power k ∂μI) ≤ Real.sqrt (levelEnergy (power k) x 0) ^ power k :=
  (global_power_eq k x).le

namespace MomentLimit

variable {p q R : ℝ}

theorem integrable {x : IntegrableSpace} (hp : 0 ≤ p) (hx : HasPower p x) :
    Integrable (fun t => ‖x t‖ ^ p) μI := by
  simpa only [ENNReal.toReal_ofReal hp] using hx.integrable_norm_rpow'

theorem high (hpq : p < q) (hR : 0 < R) {x : ℝ} (hx : R ≤ x) :
    x ^ p ≤ R ^ (-(q-p)) * x ^ q := by
  have h := Real.rpow_le_rpow_of_nonpos hR hx (neg_nonpos.mpr (sub_nonneg.mpr hpq.le))
  have he : x ^ (-(q-p)) * x ^ q = x ^ p := by
    rw [← Real.rpow_add (hR.trans_le hx)]
    ring_nf
  exact he.ge.trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hR.le.trans hx) q))

theorem split (hp : 1 < p) (hpq : p < q) (hR : 0 < R) {x : ℝ} (hx : 0 ≤ x) :
    x ^ p ≤ R ^ (p-1) * x + R ^ (-(q-p)) * x ^ q := by
  rcases le_total R x with h | h
  · exact (high hpq hR h).trans (le_add_of_nonneg_left (by positivity))
  · have he : x ^ (p-1) * x = x ^ p := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp.le) zero_le_one,sub_add_cancel]
    exact (he.ge.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx h (sub_nonneg.mpr hp.le)) hx)).trans
        (le_add_of_nonneg_right (by positivity))

theorem estimate (hp : 1 < p) (hpq : p < q) (hR : 0 < R) {x : IntegrableSpace}
    (hx : HasPower p x) (hx' : HasPower q x) :
    (∫ t, ‖x t‖ ^ p ∂μI) ≤
      R ^ (p-1) * ‖x‖ + R ^ (-(q-p)) * ∫ t, ‖x t‖ ^ q ∂μI := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := hp0.trans hpq
  have hlow := (L1.integrable_coeFn x).norm.const_mul (R ^ (p-1))
  have hhigh := (integrable hq0.le hx').const_mul (R ^ (-(q-p)))
  rw [L1.norm_eq_integral_norm,← integral_const_mul,← integral_const_mul,
    ← integral_add hlow hhigh]
  exact integral_mono (integrable hp0.le hx) (hlow.add hhigh) (fun _ => split hp hpq hR (norm_nonneg _))

theorem choose_threshold (hpq : p < q) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R ^ (-(q-p)) * M < ε := by
  have ht : Tendsto (fun r : ℝ => r ^ (-(q-p)) * M) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul_const M
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists

theorem tendsto (hp : 1 < p) (hpq : p < q) (x : ℕ → IntegrableSpace)
    (hx : ∀ i, HasPower p (x i)) (hx' : ∀ i, HasPower q (x i))
    {M : ℝ} (hb : ∀ i, (∫ t, ‖x i t‖ ^ q ∂μI) ≤ M)
    (ht : Tendsto (fun i => ‖x i‖) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t, ‖x i t‖ ^ p ∂μI) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hr'⟩ := choose_threshold hpq M (half_pos hε)
  have hh : Tendsto (fun i => r ^ (p-1) * ‖x i‖) atTop (𝓝 0) := by
    simpa using ht.const_mul (r ^ (p-1))
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hε))] with i hi
  have hn : 0 ≤ ∫ t, ‖x i t‖ ^ p ∂μI := integral_nonneg (fun _ => by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  have hhigh := mul_le_mul_of_nonneg_left (hb i) (Real.rpow_nonneg hr.le (-(q-p)))
  exact (estimate hp hpq hr (hx i) (hx' i)).trans_lt (by linarith only [hi,hr',hhigh])

end MomentLimit
end BL.Q6
