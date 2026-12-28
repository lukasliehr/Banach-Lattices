import Lean_Code.Approximation.Weighted.Estimates

/-! # Dominated convergence and simple functions on the weighted diagonal -/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace BL.A1.Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable (D : Weighted μ I)

/-- L² convergence and a single order bound imply convergence in the
weighted space. The dominating summable series comes from the order bound. -/
theorem tendsto_of_dominated {x : ℕ → D.X} {y : D.X} (z : D.X)
    (ht : Tendsto (fun n => D.ι (x n)) atTop (𝓝 (D.ι y)))
    (hb : ∀ n, |x n| ≤ z) : Tendsto x atTop (𝓝 y) := by
  let f (n : ℕ) (i : Option I) := ‖(x n - y).val i‖ ^ D.p
  let b (i : Option I) := ‖(z + |y|).val i‖ ^ D.p
  have hs : Summable b := by
    simpa only [D.exponent_real] using
      (lp.memℓp (z + |y|).val).summable D.exponent_pos
  have hpt (i : Option I) : Tendsto (fun n => (x n).val i) atTop (𝓝 (y.val i)) := by
    cases i with
    | none => exact ht
    | some i =>
      simp_rw [D.coord]
      exact tendsto_const_nhds.smul (((cut μ (D.meas i)).continuous.tendsto _).comp ht)
  have hc (i : Option I) : Tendsto (fun n => f n i) atTop (𝓝 0) := by
    have hh := (tendsto_iff_norm_sub_tendsto_zero.mp (hpt i)).rpow_const
      (p := D.p) (Or.inr D.p_pos.le)
    rw [Real.zero_rpow D.p_pos.ne'] at hh
    exact hh
  have hdom (n : ℕ) (i : Option I) : ‖f n i‖ ≤ b i := by
    have hxy : |x n - y| ≤ z + |y| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (add_le_add (hb n) (abs_neg y).le)
    have hle : |(x n - y).val i| ≤ (z + |y|).val i := hxy i
    unfold f
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_le_norm_of_abs_le_abs (hle.trans (le_abs_self _))) D.p_pos.le
  have hsum : Tendsto (fun n => ∑' i, f n i) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (g := fun _ => (0 : ℝ)) hs hc (Eventually.of_forall hdom)
  have he (n : ℕ) : ∑' i, f n i = ‖x n - y‖ ^ D.p := by
    simpa only [D.exponent_real] using!
      (lp.norm_rpow_eq_tsum D.exponent_pos (x n - y).val).symm
  simp_rw [he] at hsum
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.rpow_rpow_inv (norm_nonneg _) D.p_pos.ne',
    Real.zero_rpow (inv_ne_zero D.p_pos.ne')] using
    hsum.rpow_const (p := D.p⁻¹) (Or.inr (inv_nonneg.mpr D.p_pos.le))

variable [IsProbabilityMeasure μ]

/-- Every element is a weighted norm limit of bounded measurable simple
functions. The approximations are dominated by twice the original modulus. -/
theorem dense_simple : Dense {x : D.X | ∃ f : SimpleFunc Ω ℝ, ⇑(D.ι x) =ᵐ[μ] f} := by
  intro x
  let f := D.ι x
  have hm : Measurable (⇑f) := (Lp.stronglyMeasurable f).measurable
  let s (n : ℕ) := SimpleFunc.approxOn (⇑f) hm (Set.range (⇑f) ∪ {0}) 0 (by simp) n
  have hs (n : ℕ) : MemLp (⇑(s n)) 2 μ :=
    SimpleFunc.memLp_approxOn_range hm (Lp.memLp f) n
  let g (n : ℕ) := (hs n).toLp (s n)
  have hgs (n : ℕ) : ⇑(g n) =ᵐ[μ] (s n) := by unfold g; exact MemLp.coeFn_toLp _
  have hg (n : ℕ) : Memℓp (D.tuple (g n)) D.exponent := by
    obtain ⟨C, hC⟩ := (s n).exists_forall_norm_le
    apply D.tuple_mem_of_ae _ (le_max_right C 0)
    filter_upwards [hgs n] with t ht
    rw [ht, ← Real.norm_eq_abs]
    exact (hC t).trans (le_max_left _ _)
  let y (n : ℕ) := D.pack (g n) (hg n)
  have hlim : Tendsto (fun n => D.ι (y n)) atTop (𝓝 (D.ι x)) := by
    have h := SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      hm (Lp.memLp f)
    rw [Lp.toLp_coeFn] at h
    exact h
  have hb (n : ℕ) : |y n| ≤ |x| + |x| := by
    apply (D.ι_le_iff _ _).mp
    rw [D.ι_abs, map_add, D.ι_abs]
    change |g n| ≤ |f| + |f|
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_abs (g n), Lp.coeFn_add |f| |f|, Lp.coeFn_abs f, hgs n]
      with t h₁ h₂ h₃ h₄
    simp only [h₁, h₂, Pi.add_apply, h₃, h₄, ← Real.norm_eq_abs]
    exact SimpleFunc.norm_approxOn_zero_le hm (s := Set.range (⇑f) ∪ {0}) (by simp) t n
  exact mem_closure_of_tendsto (D.tendsto_of_dominated _ hlim hb)
    (Eventually.of_forall fun n => ⟨s n, hgs n⟩)

theorem dense_bounded :
    Dense {x : D.X | ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂μ, |D.ι x t| ≤ C} := by
  apply D.dense_simple.mono
  rintro x ⟨f, hf⟩
  obtain ⟨C, hC⟩ := f.exists_forall_norm_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hf] with t ht
  rw [ht, ← Real.norm_eq_abs]
  exact (hC t).trans (le_max_left _ _)

/-- Clipping is continuous in L² and gives a common pointwise bound. -/
def clip (C : ℝ) (f : H μ) : H μ :=
  (f ⊓ Lp.const 2 μ C) ⊔ -(Lp.const 2 μ C)

theorem clip_ae (C : ℝ) (f : H μ) :
    ⇑(clip C f) =ᵐ[μ] fun x => (f x ⊓ C) ⊔ -C := by
  let c := Lp.const 2 μ C
  filter_upwards [Lp.coeFn_sup (f ⊓ c) (-c), Lp.coeFn_inf f c, Lp.coeFn_neg c,
    Lp.coeFn_const 2 μ C] with x h₁ h₂ h₃ h₄
  change c x = C at h₄
  change ((f ⊓ c) ⊔ -c : H μ) x = _
  rw [h₁, Pi.sup_apply, h₂, Pi.inf_apply, h₃, Pi.neg_apply, h₄]

theorem clip_bound {C : ℝ} (hC : 0 ≤ C) (f : H μ) :
    ∀ᵐ x ∂μ, |clip C f x| ≤ C := by
  filter_upwards [clip_ae C f] with x hx
  rw [hx, abs_le]
  exact ⟨le_sup_right, sup_le inf_le_right (neg_le_self hC)⟩

theorem clip_fixed {C : ℝ} (f : H μ) (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : clip C f = f := by
  apply Lp.ext
  filter_upwards [clip_ae C f, hf] with x he hx
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [he, inf_eq_left.mpr hu, sup_eq_left.mpr hl]

/-- L² density passes to the weighted graph if the approximating family
is stable under constant clipping. -/
theorem dense_of_L2 {K : Set (H μ)} (hd : Dense K)
    (hc : ∀ (C : ℝ), 0 ≤ C → ∀ f ∈ K, clip C f ∈ K) :
    Dense {x : D.X | D.ι x ∈ K} := by
  intro x
  refine closure_minimal ?_ isClosed_closure (D.dense_bounded x)
  rintro y ⟨C, hC, hy⟩
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp (hd (D.ι y))
  have hg (n : ℕ) := D.tuple_mem_of_ae _ hC (clip_bound hC (f n))
  let z (n : ℕ) := D.pack (clip C (f n)) (hg n)
  have ht : Tendsto (fun n => D.ι (z n)) atTop (𝓝 (D.ι y)) := by
    have hh : Continuous (clip C : H μ → H μ) :=
      (continuous_id.inf continuous_const).sup continuous_const
    have h := (hh.tendsto _).comp hlim
    rw [clip_fixed _ hy] at h
    exact h
  let c : H μ := Lp.const 2 μ C
  have hc' : ∀ᵐ t ∂μ, |c t| ≤ C := by
    filter_upwards [Lp.coeFn_const 2 μ C] with t he
    change c t = C at he
    rw [he, abs_of_nonneg hC]
  let w := D.pack c (D.tuple_mem_of_ae _ hC hc')
  have hb (n : ℕ) : |z n| ≤ w := by
    apply (D.ι_le_iff _ _).mp
    rw [D.ι_abs]
    change |clip C (f n)| ≤ c
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_abs (clip C (f n)), clip_bound hC (f n), Lp.coeFn_const 2 μ C]
      with t he hu ht'
    change c t = C at ht'
    rw [he, ht']
    exact hu
  exact mem_closure_of_tendsto (D.tendsto_of_dominated w ht hb)
    (Eventually.of_forall fun n => hc C hC (f n) (hf n))

end BL.A1.Weighted
