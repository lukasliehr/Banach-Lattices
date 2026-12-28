import Lean_Code.Dyadic.Transform.Stop

/-! # Weak type one and the distribution estimate for a split input -/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal Classical
noncomputable section

namespace BL.Q6.Transform
open Q8

def tail (f : I → ℝ) (t : ℝ) : ℝ := μI.real {x | t < ‖f x‖}

lemma tail_congr {f g : I → ℝ} (t : ℝ) (h : f =ᵐ[μI] g) : tail f t = tail g t := by
  apply measureReal_congr
  filter_upwards [h] with x hx
  change (t < ‖f x‖) = (t < ‖g x‖)
  rw [hx]

lemma tail_add (f g : I → ℝ) (t : ℝ) :
    tail (f + g) t ≤ tail f (t/2) + tail g (t/2) := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro x hx
  change t < ‖f x + g x‖ at hx
  change t/2 < ‖f x‖ ∨ t/2 < ‖g x‖
  by_contra! h
  linarith [norm_add_le (f x) (g x), h.1, h.2]

variable (d : ℕ → ℝ) (s : Finset ℕ) (hd : TailBound d s)

include hd

lemma weak_two {f : I → ℝ} (hf : MemLp f 2 μI) {t : ℝ} (ht : 0 < t) :
    t^2 * tail (raw d s f) t ≤ ∫ x, ‖f x‖^2 ∂μI := by
  have hg : Integrable (fun x => ‖raw d s f x‖^2) μI := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (raw_memLp d s (by norm_num : (1:ℝ≥0∞) ≤ 2) hf).integrable_norm_rpow'
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun _ => sq_nonneg _)) hg (t^2)
  refine le_trans ?_ (hu.trans (square_integral d s hd hf))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ h =>
    pow_le_pow_left₀ ht.le (le_of_lt h) 2)) (sq_nonneg _)

/-- The stopped function has L² norm squared at most twice the threshold
times the L¹ norm. The transform is unchanged outside the stopped cells. -/
theorem weak_one {f : I → ℝ} (hf : Integrable f μI) {t : ℝ} (ht : 0 < t) :
    t * tail (raw d s f) t ≤ 3 * ∫ x, ‖f x‖ ∂μI := by
  by_cases hroot : (∫ x, ‖f x‖ ∂μI) ≤ t
  swap
  · have hsmall : tail (raw d s f) t ≤ 1 := measureReal_le_one
    exact (mul_le_of_le_one_right ht.le hsmall).trans (by linarith)
  obtain ⟨N,hN⟩ := s.exists_nat_subset_range
  obtain ⟨g,q,h⟩ := stop hf t ht hroot N
  have hlarge : tail (raw d s f) t ≤ μI.real {x | t ≤ q x} + tail (raw d s g) t := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro x hx
    by_cases hq : t ≤ q x
    · exact Or.inl hq
    · have he : raw d s g x = raw d s f x := by
        exact Finset.sum_congr rfl fun i hi =>
          congrArg (d i * ·) ((h.safe x (le_of_not_ge hq)).2 i (Finset.mem_range.mp (hN hi)).le)
      exact Or.inr (show t < ‖raw d s g x‖ by rw [he]; exact hx)
  have hbad : t * μI.real {x | t ≤ q x} ≤ ∫ x, ‖f x‖ ∂μI :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
      (fun x => (norm_nonneg _).trans (h.le x))) h.intQ t).trans_eq h.mass
  have hmem : MemLp g 2 μI := MemLp.of_bound h.intG.aestronglyMeasurable (2*t)
    (Eventually.of_forall (fun x => (h.le x).trans (h.bound x)))
  have hi : Integrable (fun x => ‖g x‖^2) μI := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem.integrable_norm_rpow'
  have hsq : (∫ x, ‖g x‖^2 ∂μI) ≤ 2*t*(∫ x, ‖f x‖ ∂μI) := by
    rw [← h.mass, ← integral_const_mul]
    apply integral_mono hi (h.intQ.const_mul (2*t))
    intro x
    change ‖g x‖ ^ 2 ≤ 2*t * q x
    rw [sq]
    exact mul_le_mul ((h.le x).trans (h.bound x)) (h.le x) (norm_nonneg _) (by positivity)
  have hg : t * tail (raw d s g) t ≤ 2 * ∫ x, ‖f x‖ ∂μI := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [(weak_two d s hd hmem ht).trans hsq]
  exact (mul_le_mul_of_nonneg_left hlarge ht.le).trans (by linarith)

/-- Split the input at the same height t, and test the two outputs at t/2. -/
theorem distribution {f : I → ℝ} (hf : Integrable f μI) (hm : Measurable f)
    {t : ℝ} (ht : 0 < t) :
    tail (raw d s f) t ≤
      (6 / t) * (∫ x in {x | t < ‖f x‖}, ‖f x‖ ∂μI) +
      (4 / t^2) * (∫ x in {x | ‖f x‖ ≤ t}, ‖f x‖^2 ∂μI) := by
  let A := {x | t < ‖f x‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm.norm
  let g := A.indicator f
  let k := Aᶜ.indicator f
  have hg : Integrable g μI := hf.indicator hA
  have hk : MemLp k 2 μI := by
    apply MemLp.of_bound (hm.indicator hA.compl).aestronglyMeasurable t
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ A
    · rw [indicator_of_notMem (notMem_compl_iff.mpr h), norm_zero]
      exact ht.le
    · rw [indicator_of_mem (mem_compl h)]
      exact le_of_not_gt h
  have he : g + k = f := by unfold g k; rw [indicator_compl, add_sub_cancel]
  have hr := raw_add d s hg (hk.integrable (by norm_num))
  rw [he] at hr
  rw [tail_congr t hr]
  refine (tail_add _ _ _).trans (add_le_add ?_ ?_)
  · have h₁ := weak_one d s hd hg (half_pos ht)
    have h' : (∫ x, ‖g x‖ ∂μI) = ∫ x in A, ‖f x‖ ∂μI := by
      unfold g
      simp only [norm_indicator_eq_indicator_norm, integral_indicator hA]
    rw [h'] at h₁
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    unfold A at *
    linarith
  · have h₂ := weak_two d s hd hk (half_pos ht)
    have h' : (∫ x, ‖k x‖^2 ∂μI) = ∫ x in {x | ‖f x‖ ≤ t}, ‖f x‖^2 ∂μI := by
      have ha : {x | ‖f x‖ ≤ t} = Aᶜ := by ext; simp [A]
      rw [ha, ← integral_indicator hA.compl]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      unfold k
      by_cases h : x ∈ Aᶜ <;> simp [h]
    rw [h'] at h₂
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < t^2)]
    linarith

end BL.Q6.Transform
