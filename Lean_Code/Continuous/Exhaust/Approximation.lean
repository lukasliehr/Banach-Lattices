import Mathlib

/-!
For a norm-compact family of functions, use the family itself as a compact
space and exchange the arguments of the evaluation map. A finite cover by
small oscillation sets gives a single positive finite-rank contraction.
-/

open Filter Set Topology

namespace BL.Q7

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]

/-- A finite family of sample points and a subordinate partition control
oscillations uniformly for every member of the prescribed compact set. -/
private lemma samplingPartition (A : Set C(K, ℝ)) (hA : IsCompact A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset K) (ρ : PartitionOfUnity (↥s) K univ),
      ∀ (i : ↥s) (x : K), ρ i x ≠ 0 → ∀ f ∈ A, |f i - f x| ≤ δ := by
  classical
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let ev : C(K × A, ℝ) :=
    ⟨fun p => p.2.val p.1, (continuous_subtype_val.comp continuous_snd).eval continuous_fst⟩
  let V := ev.curry
  let U (i : K) := V ⁻¹' Metric.ball (V i) δ
  have ho (i) : IsOpen (U i) := Metric.isOpen_ball.preimage V.continuous
  have hc : univ ⊆ ⋃ i, U i :=
    fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ ho hc
  have hs' : univ ⊆ ⋃ i : ↥s, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi', hu⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hi'⟩, hu⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : ↥s => U i) (fun i => ho i) hs'
  refine ⟨s, ρ, ?_⟩
  intro i x hx f hf
  have hm : x ∈ U i := hρ i (subset_tsupport (ρ i) hx)
  have hd : dist (V x) (V i) < δ := Metric.mem_ball.mp hm
  rw [← Real.dist_eq, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := V x) (g := V i) ⟨f, hf⟩).trans hd.le

/-- Finite sampling with nonnegative weights of sum one is a positive
finite-rank contraction, unital for the constant function. -/
private lemma sampleOperator {s : Finset K} (ρ : PartitionOfUnity (↥s) K univ) :
    ∃ T : C(K, ℝ) →L[ℝ] C(K, ℝ),
      FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧ ‖T‖ ≤ 1 ∧
      (∀ f, 0 ≤ f → 0 ≤ T f) ∧ T 1 = 1 ∧
      ∀ f x, T f x = ∑ i : ↥s, f i * ρ i x := by
  classical
  let T : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
    ∑ i : ↥s, (ContinuousMap.evalCLM ℝ (M := ℝ) i.val).smulRight (ρ i)
  have hT (f) : T f = ∑ i : ↥s, f i • ρ i := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousMap.evalCLM_apply]
  have hTx (f) (x) : T f x = ∑ i : ↥s, f i * ρ i x := by
    simp only [hT, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hsum (x : K) : ∑ i : ↥s, ρ i x = 1 :=
    ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  refine ⟨T, ?_, ?_, ?_, ?_, hTx⟩
  · have hfin := FiniteDimensional.span_of_finite ℝ (Set.finite_range (fun i => ρ i))
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (Set.range fun i => ρ i))
    rintro _ ⟨f, rfl⟩
    change T f ∈ _
    rw [hT]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  · apply T.opNorm_le_bound zero_le_one
    intro f
    rw [one_mul]
    refine ((T f).norm_le (norm_nonneg _)).mpr (fun x => ?_)
    rw [hTx, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : ↥s, ‖f‖ * ρ i x := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (ρ.nonneg i x), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (ρ.nonneg _ _)
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro f hf
    apply ContinuousMap.le_def.mpr
    intro x
    rw [hTx, ContinuousMap.zero_apply]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ContinuousMap.le_def.mp hf i) (ρ.nonneg i x))
  · ext x
    simp only [hTx, ContinuousMap.one_apply, one_mul, hsum]

/-- Positive metric approximation on any compact Hausdorff space, uniformly
on each norm-compact family of continuous functions. -/
theorem continuous_metricApproximation (A : Set C(K, ℝ)) (hA : IsCompact A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : C(K, ℝ) →L[ℝ] C(K, ℝ),
      FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧ ‖T‖ ≤ 1 ∧
      (∀ f, 0 ≤ f → 0 ≤ T f) ∧ T 1 = 1 ∧ ∀ f ∈ A, ‖T f - f‖ < ε := by
  classical
  obtain ⟨s, ρ, hρ⟩ := samplingPartition A hA (half_pos hε)
  obtain ⟨T, hfin, hnorm, hpos, hone, hT⟩ := sampleOperator ρ
  refine ⟨T, hfin, hnorm, hpos, hone, ?_⟩
  intro f hf
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine ((T f - f).norm_le (half_pos hε).le).mpr (fun x => ?_)
  have hsum : ∑ i : ↥s, ρ i x = 1 :=
    ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  have herr : (T f - f) x = ∑ i : ↥s, (f i - f x) * ρ i x := by
    simp only [ContinuousMap.sub_apply, hT, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, mul_one]
  rw [herr, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : ↥s, ε / 2 * ρ i x := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : ρ i x = 0
      · simp [hi]
      · rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
        exact mul_le_mul_of_nonneg_right (hρ _ _ hi f hf) (ρ.nonneg _ _)
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- The interval example is separable and has the metric approximation property. -/
theorem interval_map :
    TopologicalSpace.SeparableSpace C(Set.Icc (0 : ℝ) 1, ℝ) ∧
    ∀ A : Set C(Set.Icc (0 : ℝ) 1, ℝ), IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ),
        FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
        ‖T‖ ≤ 1 ∧ ∀ f ∈ A, ‖T f - f‖ < ε := by
  refine ⟨inferInstance, ?_⟩
  intro A hA ε hε
  obtain ⟨T, hfin, hnorm, _, _, hT⟩ := continuous_metricApproximation A hA ε hε
  exact ⟨T, hfin, hnorm, hT⟩

end BL.Q7
