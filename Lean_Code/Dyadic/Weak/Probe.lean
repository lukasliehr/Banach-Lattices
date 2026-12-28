import Lean_Code.Dyadic.Weak.Truncate

/-! # Weak-star null norming probes and their Hilbert space representatives -/

open Filter Topology MeasureTheory TopologicalSpace
open scoped BL ENNReal RealInnerProductSpace
noncomputable section
namespace BL.Q3.Weak
open BL.Q8 BL.Q8.Spec BL.Q8.Spec.Space

abbrev Probe := StrongDual ℝ IntegrableSpace
def StarNull (g : ℕ → Probe) : Prop :=
  ∀ x : IntegrableSpace, Tendsto (fun n => g n x) atTop (𝓝 0)

/-- Center a sequence of norming functionals by a weak-star cluster point.
Only separability of L¹ is needed for the subsequence. -/
theorem probes (x : ℕ → IntegrableSpace)
    (hw : ∀ f : Probe, Tendsto (fun n => f (x n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hlo : ∀ n, ε ≤ ‖x n‖) :
    ∃ (g : ℕ → Probe) (q : ℕ → ℕ), StarNull g ∧ (∀ i, ‖g i‖ ≤ 2) ∧
      ∀ i, ε / 2 ≤ g i (x (q i)) := by
  let _ := square_separable
  let _ : SeparableSpace IntegrableSpace := toOne_dense.separableSpace (toOne 2).continuous
  choose f hf he using fun i => exists_dual_vector'' ℝ (x i)
  let a := fun i => StrongDual.toWeakDual (f i)
  have hc := WeakDual.isSeqCompact_closedBall ℝ IntegrableSpace 0 1
  obtain ⟨z,hz,q,hq,ht⟩ := hc (x := a) (fun i => by
    change f i ∈ Metric.closedBall (0 : Probe) 1
    simpa using hf i)
  let b := WeakDual.toStrongDual z
  have hb : ‖b‖ ≤ 1 := by
    change b ∈ Metric.closedBall (0 : Probe) 1 at hz
    simpa using hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((hw b).comp hq.tendsto_atTop).eventually_lt_const (half_pos hε))
  refine ⟨fun i => f (q (i+N)) - b, fun i => q (i+N),?_,?_,?_⟩
  · intro y
    have hu : Tendsto (fun i => f (q i) y) atTop (𝓝 (b y)) :=
      ((WeakDual.eval_continuous y).tendsto z).comp ht
    have hv := (hu.comp (tendsto_add_atTop_nat N)).sub_const (b y)
    rw [sub_self] at hv
    exact hv
  · intro i
    exact (norm_sub_le _ _).trans (by linarith [hf (q (i+N))])
  · intro i
    have h : b (x (q (i+N))) < ε/2 := hN _ (Nat.le_add_left N i)
    change ε/2 ≤ f (q (i+N)) (x (q (i+N))) - b (x (q (i+N)))
    rw [he]
    change ε/2 ≤ ‖x (q (i+N))‖ - _
    linarith [hlo (q (i+N))]

def vector (L : SquareSpace →L[ℝ] IntegrableSpace) (g : Probe) : SquareSpace :=
  (InnerProductSpace.toDual ℝ SquareSpace).symm (g.comp L)

theorem vector_norm (L : SquareSpace →L[ℝ] IntegrableSpace) (g : Probe) :
    ‖vector L g‖ ≤ ‖g‖ * ‖L‖ :=
  ((InnerProductSpace.toDual ℝ SquareSpace).symm.norm_map _).le.trans
    (g.opNorm_comp_le L)

theorem read_vector (L : SquareSpace →L[ℝ] IntegrableSpace) (g : Probe) (y : SquareSpace) :
    g (L y) = ⟪vector L g, y⟫ := by
  rw [vector, InnerProductSpace.toDual_symm_apply]
  rfl

theorem scalar_integrable (x : SquareSpace) : Integrable x μI :=
  (L1.integrable_coeFn (toOne 2 x)).congr (toOne_ae 2 x)

theorem inner_limit (x y : SquareSpace) (R : ℝ) (hy : ∀ᵐ t ∂μI, ‖y t‖ ≤ R) :
    |⟪x,y⟫| ≤ ‖toOne 2 x‖ * R := by
  rw [← Real.norm_eq_abs,L2.inner_def,L1.norm_eq_integral_norm,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (L2.integrable_inner (𝕜 := ℝ) x y).norm
    ((L1.integrable_coeFn (toOne 2 x)).norm.mul_const R) ?_)
  filter_upwards [hy,toOne_ae 2 x] with t ht he
  rw [he, Real.inner_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)


theorem read_indicator (L : SquareSpace →L[ℝ] IntegrableSpace)
    (g : Probe) {B : Set unitInterval} (hB : MeasurableSet B) :
    g (L (indicLp 2 hB)) = ∫ t in B, vector L g t ∂μI := by
  rw [read_vector, real_inner_comm]
  exact L2.inner_indicatorConstLp_one hB (measure_ne_top μI _) _

theorem indicator_norm {A : Set unitInterval} (hA : MeasurableSet A) :
    ‖indicLp 2 hA‖ = Real.sqrt (μI.real A) := by
  unfold indicLp
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,Real.sqrt_eq_rpow]
  norm_num

private theorem threshold (z : SquareSpace) {a : ℝ} (ha : 0 < a) :
    ‖toOne 2 z‖ ≤ a + (∫ t in {t | a ≤ z t}, z t ∂μI) +
      (∫ t in {t | a ≤ -z t}, -z t ∂μI) := by
  let B : Set unitInterval := {t | a ≤ z t}
  let C : Set unitInterval := {t | a ≤ -z t}
  have hB : MeasurableSet B := measurableSet_le measurable_const (Lp.stronglyMeasurable z).measurable
  have hC : MeasurableSet C :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable z).measurable.neg
  have hz := scalar_integrable z
  have hconst : (∫ _t : unitInterval, a ∂μI) = a := by simp
  rw [L1.norm_eq_integral_norm]
  calc
    _ ≤ ∫ t, a + B.indicator (⇑z) t + C.indicator (fun t => -z t) t ∂μI := by
      apply integral_mono_ae (L1.integrable_coeFn _).norm
        (((integrable_const a).add (hz.indicator hB)).add (hz.neg.indicator hC))
      filter_upwards [toOne_ae 2 z] with t ht
      rw [ht,Real.norm_eq_abs]
      by_cases h : a ≤ z t
      · have h' : ¬ a ≤ -z t := by linarith
        simp [B,C,h,h',abs_of_nonneg (ha.le.trans h),ha.le]
      · by_cases h' : a ≤ -z t
        · have hz' : z t ≤ 0 := by linarith
          simp [B,C,h,h',abs_of_nonpos hz',ha.le]
        · have he : |z t| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
          simpa [B,C,h,h'] using he
    _ = _ := by
      rw [integral_add (f := fun t => a + B.indicator (⇑z) t)
          (g := C.indicator (fun t => -z t))
          ((integrable_const a).add (hz.indicator hB)) (hz.neg.indicator hC),
        integral_add (integrable_const a) (hz.indicator hB),hconst,
        integral_indicator hB,integral_indicator hC]

/-- Orient the probe so that the resulting functional is large on every
indicator carried by one measurable region of uniformly positive measure. -/
theorem orient (L : SquareSpace →L[ℝ] IntegrableSpace) (g : Probe)
    (hg : ‖g‖ ≤ 2) {a : ℝ} (ha : 0 < a) (hlarge : 3*a ≤ ‖toOne 2 (vector L g)‖) :
    ∃ (u : Probe) (B : Set unitInterval), (u = g ∨ u = -g) ∧ MeasurableSet B ∧
      (a / (2*‖L‖+1))^2 ≤ μI.real B ∧
      ∀ (A : Set unitInterval) (hA : MeasurableSet A), A ⊆ B →
        a * μI.real A ≤ u (L (indicLp 2 hA)) := by
  let z := vector L g
  let B : Set unitInterval := {t | a ≤ z t}
  let C : Set unitInterval := {t | a ≤ -z t}
  have hB : MeasurableSet B := measurableSet_le measurable_const (Lp.stronglyMeasurable z).measurable
  have hC : MeasurableSet C :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable z).measurable.neg
  have hmeasure (u : Probe) (hu : ‖u‖ ≤ 2) (D : Set unitInterval) (hD : MeasurableSet D)
      (hd : a ≤ u (L (indicLp 2 hD))) : (a / (2*‖L‖+1))^2 ≤ μI.real D := by
    apply (Real.le_sqrt (by positivity) measureReal_nonneg).mp
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ u (L (indicLp 2 hD)) := hd
      _ ≤ 2 * ‖L (indicLp 2 hD)‖ :=
        (Real.le_norm_self _).trans (u.le_of_opNorm_le hu _)
      _ ≤ 2 * (‖L‖ * ‖indicLp 2 hD‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (by norm_num)
      _ ≤ _ := by rw [indicator_norm]; linarith [Real.sqrt_nonneg (μI.real D)]
  have he : a ≤ ∫ t in B, z t ∂μI ∨ a ≤ ∫ t in C, -z t ∂μI := by
    by_contra! h
    have hu := hlarge.trans (threshold z ha)
    change 3*a ≤ a + (∫ t in B, z t ∂μI) + (∫ t in C, -z t ∂μI) at hu
    linarith
  rcases he with he | he
  · have hh : a ≤ g (L (indicLp 2 hB)) := by rw [read_indicator]; exact he
    refine ⟨g,B,Or.inl rfl,hB,hmeasure g hg B hB hh,?_⟩
    intro A hA hsub
    rw [read_indicator,mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const a).integrableOn (scalar_integrable z).integrableOn
      hA (fun t ht => hsub ht)
  · have hh : a ≤ (-g) (L (indicLp 2 hC)) := by
      rw [neg_apply,read_indicator,← integral_neg]
      exact he
    refine ⟨-g,C,Or.inr rfl,hC,hmeasure _ (by simpa using hg) C hC hh,?_⟩
    intro A hA hsub
    rw [neg_apply,read_indicator,← integral_neg,mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const a).integrableOn
      (scalar_integrable z).neg.integrableOn hA (fun t ht => hsub ht)

end BL.Q3.Weak
end
