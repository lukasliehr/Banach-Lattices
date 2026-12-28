import Mathlib

/-!
# Disjoint union of arbitrary finite measures on a common compact space

Only finite sums of section functions are integrated before passing to norm
limits. The index set need not be countable and the total measure need not
be sigma-finite.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace BL.F8.Rep

noncomputable section

variable {ι K : Type*} [MeasurableSpace ι] [MeasurableSpace K]

def joint (μ : ι → Measure K) : Measure (ι × K) :=
  Measure.sum (fun i => (μ i).map (Prod.mk i))

variable (μ : ι → Measure K)

private theorem joint_lintegral (h : ι × K → ℝ) (hh : Measurable h)
    (s : Finset ι) (hz : ∀ i ∉ s, ∀ k, h (i,k) = 0) :
    (∫⁻ p, ‖h p‖ₑ ∂joint μ) = ∑ i ∈ s, ∫⁻ k, ‖h (i,k)‖ₑ ∂μ i := by
  rw [joint, lintegral_sum_measure]
  simp_rw [lintegral_map hh.enorm measurable_prodMk_left]
  refine tsum_eq_sum ?_
  intro i hi
  simp [hz i hi]

variable [MeasurableSingletonClass ι] [TopologicalSpace K] [BorelSpace K] [CompactSpace K]
    [∀ i, IsFiniteMeasure (μ i)]

private def slice (i : ι) (h : C(K, ℝ)) : ι × K → ℝ :=
  (Prod.fst ⁻¹' ({i} : Set ι)).indicator (fun p => h p.2)

omit [MeasurableSpace ι] [MeasurableSpace K] [MeasurableSingletonClass ι]
    [BorelSpace K] [CompactSpace K] in
private theorem slice_at (i : ι) (h : C(K, ℝ)) (k : K) :
    slice i h (i,k) = h k := by simp [slice]

omit [MeasurableSpace ι] [MeasurableSpace K] [MeasurableSingletonClass ι]
    [BorelSpace K] [CompactSpace K] in
private theorem slice_away {i j : ι} (h : C(K, ℝ)) (hji : j ≠ i) (k : K) :
    slice i h (j,k) = 0 := by simp [slice, hji]

omit [CompactSpace K] in
private theorem slice_measurable (i : ι) (h : C(K, ℝ)) : Measurable (slice i h) :=
  (h.continuous.measurable.comp measurable_snd).indicator
    (measurable_fst (measurableSet_singleton i))

private theorem slice_integrable (i : ι) (h : C(K, ℝ)) : Integrable (slice i h) (joint μ) := by
  refine ⟨(slice_measurable i h).aestronglyMeasurable, ?_⟩
  have he : Integrable h (μ i) :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hasFiniteIntegral_iff_enorm, joint_lintegral μ _ (slice_measurable i h) {i}
    (fun j hj => slice_away h (by simpa using hj)), Finset.sum_singleton]
  simpa only [slice_at] using hasFiniteIntegral_iff_enorm.mp he.hasFiniteIntegral

/-- Extend a continuous function by zero away from a single section. -/
def inject (i : ι) : C(K, ℝ) →+ Lp ℝ 1 (joint μ) where
  toFun h := (slice_integrable μ i h).toL1 _
  map_zero' := by
    have hz : slice i (0 : C(K, ℝ)) = 0 := by ext x; simp [slice]
    exact (Integrable.toL1_eq_toL1_iff _ _ _ (integrable_zero _ _ _)).mpr
      (Filter.EventuallyEq.of_eq hz) |>.trans (Integrable.toL1_zero _)
  map_add' h g := by
    rw [← Integrable.toL1_add]
    apply (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
    exact Filter.EventuallyEq.of_eq (Set.indicator_add' _ _ _)

private theorem inject_ae (i : ι) (h : C(K, ℝ)) :
    ⇑(inject μ i h) =ᵐ[joint μ] slice i h :=
  (slice_integrable μ i h).coeFn_toL1

/-- Norm additivity across an arbitrary finite set of distinct sections. -/
theorem norm_sum_inject (s : Finset ι) (h : ι → C(K, ℝ)) :
    ‖∑ i ∈ s, inject μ i (h i)‖ = ∑ i ∈ s, ∫ k, |h i k| ∂μ i := by
  let F : ι × K → ℝ := fun p => ∑ i ∈ s, slice i (h i) p
  have hm : Measurable F := s.measurable_sum (fun i _ => slice_measurable _ _)
  have he : ⇑(∑ i ∈ s, inject μ i (h i)) =ᵐ[joint μ] F := by
    refine (Lp.coeFn_finsetSum s (fun i => inject μ i (h i))).trans ?_
    have hall : ∀ᵐ p ∂joint μ, ∀ i ∈ s, inject μ i (h i) p = slice i (h i) p :=
      (eventually_all_finset s).mpr (fun i _ => inject_ae μ i (h i))
    filter_upwards [hall] with p hp
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl hp
  have hout (i) (hi : i ∉ s) (k) : F (i,k) = 0 :=
    Finset.sum_eq_zero (fun j hj => slice_away _ (by rintro rfl; exact hi hj) _)
  have hin (i) (hi : i ∈ s) (k) : F (i,k) = h i k := by
    unfold F
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => slice_away _ (Ne.symm hji) _), slice_at]
  have hi (i : ι) : Integrable (h i) (μ i) :=
    (h i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he' : (fun p => ‖(∑ i ∈ s, inject μ i (h i)) p‖ₑ) =ᵐ[joint μ]
      (fun p => ‖F p‖ₑ) := he.fun_comp (fun a : ℝ => ‖a‖ₑ)
  rw [L1.norm_def, lintegral_congr_ae he',
    joint_lintegral μ F hm s hout]
  have hsum : (∑ i ∈ s, ∫⁻ k, ‖F (i,k)‖ₑ ∂μ i) =
      ENNReal.ofReal (∑ i ∈ s, ∫ k, |h i k| ∂μ i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))]
    refine Finset.sum_congr rfl (fun i his => ?_)
    simp only [hin i his, ← Real.norm_eq_abs]
    exact (ofReal_integral_norm_eq_lintegral_enorm (hi i)).symm
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg
    (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)))]

theorem norm_inject (i : ι) (h : C(K, ℝ)) :
    ‖inject μ i h‖ = ∫ k, |h k| ∂μ i := by
  simpa using norm_sum_inject μ {i} (fun _ => h)

end
end BL.F8.Rep
