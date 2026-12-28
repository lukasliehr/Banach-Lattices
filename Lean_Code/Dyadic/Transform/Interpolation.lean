import Lean_Code.Dyadic.Transform.Layers

/-!
# Interpolation of the signed dyadic transform

On each horizontal layer the weak and square estimates bound the mass
above the output threshold. Integrating gives the constants
6p/(p - 1) and 4p/(2 - p), with their sum at most 48 on the stated range.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal Classical
noncomputable section

namespace BL.Q6.Transform
open Q8

private theorem layer_out (p : ℝ) (f : I → ℝ) (hf : Measurable f) (t : ℝ) :
    layer (outKernel p) f t = tail f t * t^(p-1) := by
  let A := {x | t < ‖f x‖}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hf.norm
  have he : (fun x => outKernel p t ‖f x‖) = A.indicator (fun _ => t^(p-1)) := by
    funext x
    simp [outKernel, A, Set.indicator]
  rw [layer, he, integral_indicator hm, setIntegral_const, smul_eq_mul]
  rfl

private theorem layer_high (p : ℝ) (f : I → ℝ) (hf : Measurable f) (t : ℝ) :
    layer (highKernel p) f t = t^(p-2) * ∫ x in {x | t < ‖f x‖}, ‖f x‖ ∂μI := by
  rw [layer, ← integral_indicator (measurableSet_lt measurable_const hf.norm),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  simp [highKernel, Set.indicator]

private theorem layer_low (p : ℝ) (f : I → ℝ) (hf : Measurable f) (t : ℝ) :
    layer (lowKernel p) f t = t^(p-3) * ∫ x in {x | ‖f x‖ ≤ t}, ‖f x‖^2 ∂μI := by
  rw [layer, ← integral_indicator (measurableSet_le hf.norm measurable_const),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  simp [lowKernel, Set.indicator]

variable (d : ℕ → ℝ) (s : Finset ℕ) (hd : TailBound d s)

include hd in
private theorem compare_layers (p : ℝ) (f : I → ℝ) (hm : Measurable f) (hf : Integrable f μI)
    (t : ℝ) (ht : 0 < t) :
    layer (outKernel p) (raw d s f) t ≤
      6 * layer (highKernel p) f t + 4 * layer (lowKernel p) f t := by
  rw [layer_out _ _ (raw_measurable _ _ _), layer_high _ _ hm, layer_low _ _ hm]
  refine (mul_le_mul_of_nonneg_right (distribution d s hd hf hm ht) (by positivity)).trans_eq ?_
  rw [show p-2 = (p-1)-1 by ring, Real.rpow_sub_one ht.ne' (p-1),
    show p-3 = (p-1)-2 by ring, Real.rpow_sub ht (p-1) 2, Real.rpow_two]
  ring

private theorem power_integrable {p : ℝ} (hp : 0 ≤ p) {f : I → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μI) : Integrable (fun x => ‖f x‖^p) μI := by
  simpa only [ENNReal.toReal_ofReal hp] using hf.integrable_norm_rpow'

include hd in
theorem interpolate {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (f : I → ℝ) (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) μI) :
    (∫ x, ‖raw d s f x‖^p ∂μI) ≤
      p * (6 * (p-1)⁻¹ + 4 * (2-p)⁻¹) * ∫ x, ‖f x‖^p ∂μI := by
  have hp0 := zero_lt_one.trans hp
  have he := ENNReal.one_le_ofReal.mpr hp.le
  have hi := power_integrable hp0.le hf
  obtain ⟨hout,eout⟩ := (out_kernel hp0).layers hp0 (by positivity)
    (raw d s f) (raw_measurable d s f) (power_integrable hp0.le (raw_memLp d s he hf))
  obtain ⟨hhi,ehi⟩ := (high_kernel hp).layers hp0 (inv_pos.mpr (sub_pos.mpr hp)) f hm hi
  obtain ⟨hlo,elo⟩ := (low_kernel hp').layers hp0 (inv_pos.mpr (sub_pos.mpr hp')) f hm hi
  have hc : layer (outKernel p) (raw d s f) ≤ᵐ[heights]
      (fun t => 6 * layer (highKernel p) f t + 4 * layer (lowKernel p) f t) :=
    (show ∀ᵐ t ∂heights, 0 < t from ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => compare_layers d s hd p f hm (hf.integrable he) t ht)
  have h := integral_mono_ae hout ((hhi.const_mul 6).add (hlo.const_mul 4)) hc
  change (∫ t, layer (outKernel p) (raw d s f) t ∂heights) ≤
    ∫ t, 6 * layer (highKernel p) f t + 4 * layer (lowKernel p) f t ∂heights at h
  rw [integral_add (hhi.const_mul 6) (hlo.const_mul 4), integral_const_mul, integral_const_mul,
    eout, ehi, elo, inv_mul_le_iff₀ hp0] at h
  exact h.trans_eq (by ring)

include hd in
theorem global_bound {p : ℝ} (hp : 5/4 ≤ p) (hp' : p ≤ 3/2)
    (f : I → ℝ) (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) μI) :
    (∫ x, ‖raw d s f x‖^p ∂μI) ≤ 48 * ∫ x, ‖f x‖^p ∂μI := by
  have h1 : 1 < p := by linarith
  have h2 : p < 2 := by linarith
  have ha : (p-1)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr h1)).mpr (by linarith)
  have hb : (2-p)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr h2)).mpr (by linarith)
  have hc : p * (6 * (p-1)⁻¹ + 4 * (2-p)⁻¹) ≤ 48 := by
    have hu : 6 * (p-1)⁻¹ + 4 * (2-p)⁻¹ ≤ 32 := by linarith
    exact (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ p)).trans (by linarith)
  exact (interpolate d s hd h1 h2 f hm hf).trans
    (mul_le_mul_of_nonneg_right hc (integral_nonneg (fun _ => by positivity)))

end BL.Q6.Transform
