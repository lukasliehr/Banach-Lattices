import Lean_Code.Approximation.Trace.Levels

/-!
# Quantitative compact tests

With explicit rescaling coefficients one can prescribe both the compact set
and the lower bound. Only the sums of rescaled dual norms over finite levels
are needed, independently of the size of the compact operator.
-/

open Filter Topology Set

namespace BL.A1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

omit [NormedSpace ℝ X] in
private theorem null_of_level_bound (z : (Σ n, J n) → X) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n j, ‖z ⟨n,j⟩‖ ≤ b n) :
    Tendsto z cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds hε))
  have hfin : (⋃ n ∈ Iio N, range (Sigma.mk n : J n → Σ m, J m)).Finite :=
    (Set.finite_Iio N).biUnion (fun _ _ => Set.finite_range _)
  apply Filter.mem_cofinite.mpr
  refine hfin.subset ?_
  rintro ⟨n,j⟩ hm
  have hlt : n < N := by
    by_contra! hge
    apply hm
    change dist (z ⟨n,j⟩) 0 < ε
    rw [dist_zero_right]
    exact (h n j).trans_lt (hN n hge)
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hlt, mem_range_self j⟩⟩

private theorem rescaled_bound {ι : Type*} [Fintype ι] (g : ι → X)
    (φ : ι → X →L[ℝ] ℝ) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (T : X →L[ℝ] X) (δ : ℝ) (herr : ∀ i, ‖T (c i • g i)‖ ≤ δ) :
    |∑ i, φ i (T (g i))| ≤ (∑ i, ‖φ i‖ / c i) * δ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have h := herr i
  rw [map_smul, norm_smul, Real.norm_of_nonneg (hc i).le] at h
  rw [← Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (hc i)]
  refine (mul_le_mul_of_nonneg_right ((φ i).le_opNorm _) (hc i).le).trans ?_
  rw [mul_assoc, mul_comm _ (c i)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

namespace Levels

variable [PartialOrder X] [PosSMulMono ℝ X] {I : ℕ → Type} [∀ n, Fintype (I n)]
    (D : Levels X I J)

/-- With a summable cost b at the positive levels, the lower bound is
the reciprocal of one plus the total cost. The rescaled primal vectors
give the compact set explicitly. -/
theorem quantitative_test (hv : D.Vanishes) (hd : D.Drop)
    (u : I 0 → ℝ) (a : ∀ n, J n → ℝ)
    (hu : ∀ i, 0 < u i) (ha : ∀ n j, 0 < a n j)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hleft : ∀ n j, ‖a n j • D.left n j‖ ≤ r n)
    (hroot : ∑ i, ‖D.integral 0 i‖ / u i ≤ 1)
    {b : ℕ → ℝ} (hs : Summable b)
    (hcost : ∀ n, ∑ j, ‖D.right n j‖ / a n j ≤ b n) :
    let K := insert 0 (range (fun q : Σ n, J n => a q.1 q.2 • D.left q.1 q.2)) ∪
      range (fun i => u i • D.cell 0 i)
    IsCompact K ∧ K ⊆ Ici (0 : X) ∧ ∀ S : X →L[ℝ] X, Monotone S → IsCompactOperator S →
      ∃ x ∈ K, (1 + ∑' n, b n)⁻¹ ≤ ‖S x - x‖ := by
  intro K
  have hK : IsCompact K :=
    (null_of_level_bound _ hr hleft).isCompact_insert_range_of_cofinite.union
      (Set.finite_range _).isCompact
  refine ⟨hK, ?_, ?_⟩
  · rintro _ ((rfl | ⟨⟨n, j⟩, rfl⟩) | ⟨i, rfl⟩)
    · exact le_rfl
    · exact smul_nonneg (ha n j).le (D.left_nonneg n j)
    · exact smul_nonneg (hu i).le (D.cell_nonneg i)
  intro S hp hk
  let T := S - ContinuousLinearMap.id ℝ X
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn (show K.Nonempty from ⟨0, Or.inl (Or.inl rfl)⟩)
    T.continuous.norm.continuousOn
  let δ := ‖T x‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hdiag : 1 - δ ≤ D.diagonal 0 S := by
    have hu' (i) : ‖T (u i • D.cell 0 i)‖ ≤ δ :=
      hmax (Or.inr (mem_range_self i))
    have ht := (rescaled_bound (D.cell 0) (D.integral 0) u hu T δ hu').trans
      (mul_le_mul_of_nonneg_right hroot hδ)
    have he : D.diagonal 0 T = D.diagonal 0 S - 1 := by
      unfold T
      rw [← D.pair_partition, A2.Representation.pair_sub, D.pair_partition, D.pair_partition]
      exact congrArg (D.diagonal 0 S - ·) D.mass
    change |D.diagonal 0 T| ≤ 1 * δ at ht
    rw [he, one_mul] at ht
    linarith [(abs_le.mp ht).1]
  have hlevel (n) : D.bill n S ≤ b n * δ := by
    have ha' (j) : ‖T (a n j • D.left n j)‖ ≤ δ :=
      hmax (Or.inl (Or.inr (mem_range_self (⟨n, j⟩ : Σ n, J n))))
    have he : D.bill n T = D.bill n S := by
      simp only [bill, T, sub_apply, ContinuousLinearMap.id_apply, map_sub, D.disjoint, sub_zero]
    rw [← he]
    exact (le_abs_self _).trans ((rescaled_bound (D.left n) (D.right n) (a n) (ha n) T δ ha').trans
      (mul_le_mul_of_nonneg_right (hcost n) hδ))
  have h := hdiag.trans ((D.sum_drop hv hd S hp hk).trans
    ((D.summable_bill S).tsum_le_tsum hlevel (hs.mul_right δ)))
  rw [hs.tsum_mul_right] at h
  have hsum : 0 ≤ ∑' n, b n :=
    tsum_nonneg (fun n => (Finset.sum_nonneg
      (fun j _ => div_nonneg (norm_nonneg _) (ha n j).le)).trans (hcost n))
  refine ⟨x, hx, ?_⟩
  change (1 + ∑' n, b n)⁻¹ ≤ δ
  rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + ∑' n, b n)]
  linarith

end Levels
end BL.A1
