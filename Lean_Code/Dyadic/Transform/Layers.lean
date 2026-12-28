import Lean_Code.Dyadic.Transform.Weak

/-!
# The scalar layers for the interpolation argument

Integrate in the threshold variable t first at a fixed input value u.
The three elementary integrals yield the output moment and the two
input moments. Positivity and the explicit integrals justify Fubini.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal Classical
noncomputable section

namespace BL.Q6.Transform
open Q8

def heights : Measure ℝ := volume.restrict (Ioi 0)
instance : SigmaFinite heights := by unfold heights; infer_instance

def layer (K : ℝ → ℝ → ℝ) (f : I → ℝ) (t : ℝ) := ∫ x, K t ‖f x‖ ∂μI

def outKernel (p t u : ℝ) : ℝ := if t < u then t^(p-1) else 0
def highKernel (p t u : ℝ) : ℝ := if t < u then t^(p-2) * u else 0
def lowKernel (p t u : ℝ) : ℝ := if u ≤ t then t^(p-3) * u^2 else 0

/-- A nonnegative scalar kernel with its exact integral in the height
variable, including the zero-input boundary condition. -/
structure Kernel (K : ℝ → ℝ → ℝ) (p c : ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  nn : ∀ t u, 0 < t → 0 ≤ u → 0 ≤ K t u
  zero : ∀ t, 0 < t → K t 0 = 0
  scalar : ∀ u, 0 < u → (∫ t, K t u ∂heights) = c * u^p

private theorem up_to (r u : ℝ) (hr : -1 < r) (hu : 0 < u) :
    (∫ t, (if t < u then t^r else 0) ∂heights) = u^(r+1) / (r+1) := by
  have he : (fun t : ℝ => if t < u then t^r else 0) =
      (Iio u).indicator (fun t => t^r) := by
    funext t
    simp [Set.indicator]
  rw [he, heights, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r+1 ≠ 0), sub_zero]

private theorem beyond (r u : ℝ) (hr : r < -1) (hu : 0 < u) :
    (∫ t, (if u ≤ t then t^r else 0) ∂heights) = -u^(r+1) / (r+1) := by
  have he : (fun t : ℝ => if u ≤ t then t^r else 0) =
      (Ici u).indicator (fun t => t^r) := by
    funext t
    simp [Set.indicator]
  rw [he, heights, setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (show Ici u ⊆ Ioi 0 from fun _ hx => hu.trans_le hx),
    integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt hr hu]

theorem out_kernel {p : ℝ} (hp : 0 < p) : Kernel (outKernel p) p p⁻¹ where
  measurable := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (measurable_fst.pow_const _) measurable_const
  nn _ _ ht _ := by unfold outKernel; split <;> positivity
  zero _ ht := if_neg ht.not_gt
  scalar u hu := by
    unfold outKernel
    rw [up_to _ _ (by linarith) hu, sub_add_cancel, div_eq_inv_mul]

theorem high_kernel {p : ℝ} (hp : 1 < p) :
    Kernel (highKernel p) p (p-1)⁻¹ where
  measurable := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((measurable_fst.pow_const _).mul measurable_snd) measurable_const
  nn _ _ ht hu := by unfold highKernel; split <;> positivity
  zero _ ht := if_neg ht.not_gt
  scalar u hu := by
    have he (t : ℝ) : highKernel p t u = (if t < u then t^(p-2) else 0) * u := by
      unfold highKernel
      split <;> simp
    simp_rw [he]
    rw [integral_mul_const, up_to _ _ (by linarith) hu, show p-2+1 = p-1 by ring,
      div_eq_inv_mul, mul_assoc, ← Real.rpow_add_one hu.ne', sub_add_cancel]

theorem low_kernel {p : ℝ} (hp : p < 2) :
    Kernel (lowKernel p) p (2-p)⁻¹ where
  measurable := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((measurable_fst.pow_const _).mul (measurable_snd.pow_const (2 : ℕ))) measurable_const
  nn _ _ ht _ := by unfold lowKernel; split <;> positivity
  zero _ _ := by simp [lowKernel]
  scalar u hu := by
    have he (t : ℝ) : lowKernel p t u = (if u ≤ t then t^(p-3) else 0) * u^2 := by
      unfold lowKernel
      split <;> simp
    simp_rw [he]
    rw [integral_mul_const, beyond _ _ (by linarith) hu, show p-3+1 = p-2 by ring,
      neg_div, ← div_neg, neg_sub, div_eq_inv_mul, mul_assoc, ← Real.rpow_two,
      ← Real.rpow_add hu, sub_add_cancel]

theorem Kernel.layers {K : ℝ → ℝ → ℝ} {p c : ℝ} (h : Kernel K p c)
    (hp : 0 < p) (hc : 0 < c) (f : I → ℝ) (hm : Measurable f)
    (hf : Integrable (fun x => ‖f x‖^p) μI) :
    Integrable (layer K f) heights ∧
      (∫ t, layer K f t ∂heights) = c * ∫ x, ‖f x‖^p ∂μI := by
  let k := fun (x : I) (t : ℝ) => K t ‖f x‖
  have hpos : ∀ᵐ t ∂heights, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hz (x : I) (hx : ‖f x‖ = 0) : k x =ᵐ[heights] 0 := by
    filter_upwards [hpos] with t ht
    simp only [k, hx, h.zero t ht, Pi.zero_apply]
  have hi (x : I) : (∫ t, k x t ∂heights) = c * ‖f x‖^p := by
    rcases (norm_nonneg (f x)).eq_or_lt with hx | hx
    · rw [integral_congr_ae (hz x hx.symm), ← hx, Real.zero_rpow hp.ne', mul_zero]
      exact integral_zero _ _
    · exact h.scalar _ hx
  have hm' : Measurable (Function.uncurry k) :=
    h.measurable.comp (measurable_snd.prodMk (hm.norm.comp measurable_fst))
  have hk : Integrable (Function.uncurry k) (μI.prod heights) := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Eventually.of_forall (fun x => ?_)
      change Integrable (k x) heights
      rcases (norm_nonneg (f x)).eq_or_lt with hx | hx
      · exact (integrable_zero _ _ _).congr (hz x hx.symm).symm
      · by_contra hb
        have hpositive : 0 < ∫ t, k x t ∂heights := (hi x).symm ▸ mul_pos hc (Real.rpow_pos_of_pos hx p)
        exact hpositive.ne' (integral_undef hb)
    · apply (hf.const_mul c).congr
      refine Eventually.of_forall (fun x => ?_)
      change c * ‖f x‖^p = ∫ t, ‖k x t‖ ∂heights
      rw [← hi x]
      apply integral_congr_ae
      filter_upwards [hpos] with t ht
      exact (Real.norm_of_nonneg (h.nn t _ ht (norm_nonneg (f x)))).symm
  refine ⟨hk.integral_prod_right, ?_⟩
  exact (integral_integral_swap (f := k) hk).symm.trans (by
    simp_rw [hi]
    rw [integral_const_mul])

end BL.Q6.Transform
