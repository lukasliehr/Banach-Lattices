import Lean_Code.Approximation.Weighted.Norm

/-! # Indicator vectors and integration estimates on the weighted diagonal -/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BL.A1.Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {s t : Set Ω} (D : Weighted μ I) [IsProbabilityMeasure μ]

def base (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : MeasurableSet s) : H μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)

theorem base_ae (hs : MeasurableSet s) :
    ⇑(base μ hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := by
  unfold base
  exact indicatorConstLp_coeFn

theorem norm_base (hs : MeasurableSet s) :
    ‖base μ hs‖ = Real.sqrt (μ.real s) := by
  unfold base
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, Real.sqrt_eq_rpow]
  norm_num

theorem cut_base (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cut μ ht (base μ hs) = base μ (hs.inter ht) := by
  apply Lp.ext
  filter_upwards [cut_ae ht (base μ hs), base_ae (μ := μ) hs, base_ae (μ := μ) (hs.inter ht)]
    with x h₁ h₂ h₃
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [h₁, h₂, h₃, hx, hy]

theorem cut_norm_le_of_ae (hs : MeasurableSet s) (f : H μ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ‖cut μ hs f‖ ≤ C * Real.sqrt (μ.real s) := by
  have he : ‖cut μ hs f‖ ≤ ‖C • base μ hs‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_ae hs f, Lp.coeFn_smul C (base μ hs), base_ae (μ := μ) hs, hf]
      with x h₁ h₂ h₃ h₄
    by_cases hx : x ∈ s
    · simpa [h₁, h₂, h₃, hx, Real.norm_eq_abs, abs_of_nonneg hC] using h₄
    · simp [h₁, h₂, h₃, hx]
  rwa [norm_smul, Real.norm_of_nonneg hC, norm_base] at he

theorem l2_norm_le_of_ae (f : H μ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : ‖f‖ ≤ C := by
  have he : cut μ MeasurableSet.univ f = f := by
    apply Lp.ext
    simpa using cut_ae MeasurableSet.univ f
  simpa [he, Measure.real] using cut_norm_le_of_ae MeasurableSet.univ f hC hf

/-- Every essentially bounded real L² function defines an element of
the weighted diagonal. -/
theorem tuple_mem_of_ae (f : H μ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : Memℓp (D.tuple f) D.exponent := by
  apply (D.tuple_mem_iff f).mpr
  apply Summable.of_nonneg_of_le _ _ (D.summable.mul_left (C ^ D.p))
  · intro i
    exact Real.rpow_nonneg (mul_nonneg (D.pos i).le (norm_nonneg _)) _
  intro i
  rw [← Real.mul_rpow hC (mul_nonneg (D.pos i).le (Real.sqrt_nonneg _)), mul_left_comm C]
  exact Real.rpow_le_rpow (mul_nonneg (D.pos i).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (cut_norm_le_of_ae _ f hC hf) (D.pos i).le) D.p_pos.le

theorem norm_le_of_ae (x : D.X) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ᵐ t ∂μ, |D.ι x t| ≤ C) : ‖x‖ ≤ C * D.bound :=
  D.norm_le_of_cuts x hC (l2_norm_le_of_ae _ hC hx)
    (fun i => cut_norm_le_of_ae (D.meas i) _ hC hx)

def indic (hs : MeasurableSet s) : D.X :=
  D.pack (base μ hs) (D.tuple_mem_of_ae _ zero_le_one <| by
    filter_upwards [base_ae (μ := μ) hs] with x hx
    by_cases h : x ∈ s <;> simp [hx, h])

@[simp] theorem ι_indic (hs : MeasurableSet s) :
    D.ι (D.indic hs) = indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) := rfl

theorem indic_ae (hs : MeasurableSet s) :
    ⇑(D.ι (D.indic hs)) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := base_ae hs

theorem indic_nonneg (hs : MeasurableSet s) : 0 ≤ D.indic hs := by
  apply (D.ι_nonneg_iff _).mp
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [D.indic_ae hs, Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hx, hz]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- The indicator of a set meeting all weighted cells in proportion at
most `c` costs at most the square root of that proportion times the bound. -/
theorem norm_indic_le (hs : MeasurableSet s) {c : ℝ} (h : μ.real s ≤ c)
    (hb : ∀ i, μ.real (s ∩ D.B i) ≤ c * μ.real (D.B i)) :
    ‖D.indic hs‖ ≤ Real.sqrt c * D.bound := by
  apply D.norm_le_of_cuts _ (Real.sqrt_nonneg _)
  · change ‖base μ hs‖ ≤ _
    rw [norm_base]
    exact Real.sqrt_le_sqrt h
  intro i
  change ‖cut μ (D.meas i) (base μ hs)‖ ≤ _
  rw [cut_base, norm_base, ← Real.sqrt_mul (measureReal_nonneg.trans h)]
  exact Real.sqrt_le_sqrt (hb i)

/-- Integration on a measurable cell, pulled back along the first coordinate. -/
def integral (hs : MeasurableSet s) : D.X →L[ℝ] ℝ :=
  (innerSL ℝ (base μ hs)).comp D.ι

theorem integral_apply (hs : MeasurableSet s) (x : D.X) :
    D.integral hs x = ∫ t in s, D.ι x t ∂μ :=
  L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) _

theorem integral_mono (hs : MeasurableSet s) : Monotone (D.integral hs) := by
  intro x y h
  have he : 0 ≤ D.integral hs (y - x) := by
    rw [D.integral_apply]
    apply setIntegral_nonneg_of_ae_restrict
    apply (ae_restrict_iff' hs).mpr
    have hl := (Lp.coeFn_le _ _).mpr ((D.ι_nonneg_iff (y - x)).mpr (sub_nonneg.mpr h))
    filter_upwards [hl, Lp.coeFn_zero ℝ 2 μ] with t ht he
    intro _
    exact he.ge.trans ht
  simpa only [map_sub, sub_nonneg] using he

theorem norm_integral_le (hs : MeasurableSet s) :
    ‖D.integral hs‖ ≤ Real.sqrt (μ.real s) := by
  apply (D.integral hs).opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  change ‖inner ℝ (base μ hs) (D.ι x)‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_base]
  exact mul_le_mul_of_nonneg_left (D.norm_ι_le x) (Real.sqrt_nonneg _)

theorem integral_eq_inner_cut (hs : MeasurableSet s) (x : D.X) :
    D.integral hs x = inner ℝ (base μ hs) (cut μ hs (D.ι x)) := by
  rw [D.integral_apply, base, L2.inner_indicatorConstLp_one]
  apply setIntegral_congr_ae hs
  filter_upwards [cut_ae hs (D.ι x)] with t ht
  intro hts
  rw [ht, Set.indicator_of_mem hts]

/-- On a weighted cell, Cauchy--Schwarz gains the reciprocal weight. -/
theorem norm_integral_B_le (i : I) :
    ‖D.integral (D.meas i)‖ ≤ Real.sqrt (μ.real (D.B i)) / D.w i := by
  apply (D.integral (D.meas i)).opNorm_le_bound
    (div_nonneg (Real.sqrt_nonneg _) (D.pos i).le)
  intro x
  rw [D.integral_eq_inner_cut]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_base, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [le_div_iff₀ (D.pos i), mul_comm]
  exact D.weighted_le x i

theorem integral_abs_le (i : I) (x : D.X) :
    (∫ t in D.B i, |D.ι x t| ∂μ) ≤ Real.sqrt (μ.real (D.B i)) / D.w i * ‖x‖ := by
  have h := (D.integral (D.meas i)).le_of_opNorm_le (D.norm_integral_B_le i) |x|
  rw [norm_abs_eq_norm, D.integral_apply, D.ι_abs] at h
  have he : (∫ t in D.B i, (|D.ι x| : H μ) t ∂μ) = ∫ t in D.B i, |D.ι x t| ∂μ := by
    apply setIntegral_congr_ae (D.meas i)
    filter_upwards [Lp.coeFn_abs (D.ι x)] with t ht
    exact fun _ => ht
  rw [he] at h
  exact (Real.le_norm_self _).trans h

end BL.A1.Weighted
