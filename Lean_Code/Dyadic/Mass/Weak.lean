import Lean_Code.Dyadic.Mass

/-!
# A common subsequence of large measurable sets

View indicators in L² and extract a weakly convergent subsequence in its
unit ball. Its set integrals give simultaneous scalar limits on all
measurable sets. On a positive superlevel of the limit every fixed
measurable subset retains a common positive proportion.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped unitInterval RealInnerProductSpace
noncomputable section

namespace BL.Q3
open Q8

private theorem weak_two_subseq (x : ℕ → RealLp 2) {M : ℝ} (hb : ∀ i, ‖x i‖ ≤ M) :
    ∃ (g : RealLp 2) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ y : RealLp 2, Tendsto (fun i => ⟪y,x (φ i)⟫) atTop (𝓝 ⟪y,g⟫) := by
  let : SeparableSpace (RealLp 2) :=
    (ContinuousMap.toLp_denseRange ℝ (volume : Measure I) ℝ
      (p := 2) (by norm_num)).separableSpace (ContinuousMap.toLp 2 volume ℝ).continuous
  let T := InnerProductSpace.toDual ℝ (RealLp 2)
  let f := fun i => StrongDual.toWeakDual (T (x i))
  have hm (i) : f i ∈ (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (RealLp 2)) M) := by
    change T (x i) ∈ Metric.closedBall (0 : StrongDual ℝ (RealLp 2)) M
    rw [Metric.mem_closedBall, dist_zero_right, T.norm_map]
    exact hb i
  obtain ⟨z,_,φ,hφ,hz⟩ := WeakDual.isSeqCompact_closedBall ℝ (RealLp 2) 0 M hm
  obtain ⟨g,hg⟩ := T.surjective (WeakDual.toStrongDual z)
  refine ⟨g,φ,hφ, fun y => ?_⟩
  have he := ((WeakDual.eval_continuous y).tendsto z).comp hz
  change Tendsto (fun i => T (x (φ i)) y) atTop (𝓝 (WeakDual.toStrongDual z y)) at he
  rw [← hg] at he
  simp only [T, InnerProductSpace.toDual_apply_apply] at he
  simpa only [real_inner_comm y] using he

theorem indicator_subseq (B : ℕ → Set I) (hB : ∀ i, MeasurableSet (B i)) :
    ∃ (g : RealLp 2) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ A : Set I, MeasurableSet A →
        Tendsto (fun n => volume.real (A ∩ B (φ n))) atTop (𝓝 (∫ x in A, g x)) := by
  let f := fun i => indicLp 2 (hB i)
  have hb (i) : ‖f i‖ ≤ 1 := by
    unfold f
    rw [indicLp, norm_indicatorConstLp (by norm_num) (by norm_num),
      norm_one, one_mul]
    exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)
  have he {A U : Set I} (hA : MeasurableSet A) (hU : MeasurableSet U) :
      ⟪indicLp 2 hA, indicLp 2 hU⟫ = volume.real (A ∩ U) := by
    rw [indicLp, L2.inner_indicatorConstLp_one,
      integral_congr_ae (ae_restrict_of_ae (indicLp_ae 2 hU)), setIntegral_indicator hU,
      setIntegral_const, smul_eq_mul, mul_one]
  obtain ⟨g,φ,hφ,ht⟩ := weak_two_subseq f hb
  refine ⟨g,φ,hφ, fun A hA => ?_⟩
  have h := ht (indicLp 2 hA)
  have hg : ⟪indicLp 2 hA,g⟫ = ∫ x in A, g x := L2.inner_indicatorConstLp_one hA _ g
  simpa only [f, he hA, hg] using h

/-- After one subsequence the same set D works at every partition level. -/
theorem persistent_set (B : ℕ → Set I) (hB : ∀ i, MeasurableSet (B i))
    (hμ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ volume.real (B i)) :
    ∃ (D : Set I) (α : ℝ) (φ : ℕ → ℕ), MeasurableSet D ∧ 0 < volume.real D ∧
      0 < α ∧ StrictMono φ ∧ ∀ A : Set I, MeasurableSet A → A ⊆ D →
      ∀ᶠ i in atTop, α * volume.real A ≤ volume.real (A ∩ B (φ i)) := by
  obtain ⟨c,hc,hμ⟩ := hμ
  obtain ⟨g,φ,hφ,ht⟩ := indicator_subseq B hB
  have hg : Integrable g volume := integrable_realLp 2 g
  have hu : c ≤ ∫ t, g t := by
    have hu := ht univ MeasurableSet.univ
    simp only [univ_inter, setIntegral_univ] at hu
    exact ge_of_tendsto hu (Eventually.of_forall (fun n => hμ (φ n)))
  let D := {t : I | c/2 < g t}
  have hm : MeasurableSet D :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable g).measurable
  have hp : 0 < volume.real D := by
    by_contra! h
    have hz : volume D = 0 := (measureReal_eq_zero_iff (measure_ne_top volume D)).mp (le_antisymm h measureReal_nonneg)
    have hle : ⇑g ≤ᵐ[volume] (fun _ => c/2) := by
      rw [Filter.EventuallyLE, ae_iff]
      simpa only [not_le] using hz
    have h' := integral_mono_ae hg (integrable_const _) hle
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h'
    linarith
  refine ⟨D,c/4,φ,hm,hp,by positivity,hφ,?_⟩
  intro A hA hsub
  rcases (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt with hz | hpos
  · exact Eventually.of_forall (fun _ => by rw [← hz, mul_zero]; exact measureReal_nonneg)
  have he : (∫ _t in A, c/2) ≤ ∫ t in A, g t :=
    setIntegral_mono_on (integrable_const _).integrableOn hg.integrableOn hA
      (fun _ h => (show c/2 < _ from hsub h).le)
  rw [setIntegral_const, smul_eq_mul] at he
  have hlt : c/4 * volume.real A < ∫ t in A, g t :=
    lt_of_lt_of_le (by nlinarith) he
  exact ((ht A hA).eventually_const_lt hlt).mono (fun _ h => h.le)

end BL.Q3
