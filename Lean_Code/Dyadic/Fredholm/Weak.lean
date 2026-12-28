import Lean_Code.Dyadic.Fredholm.Defs

/-! # Weakly null unit witnesses for failure of the upper property -/

open Filter Topology TopologicalSpace
namespace BL.Q3

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem small_unit (A : E →L[ℝ] F) (h : ¬UpperSemiFredholm A)
    (M : Submodule ℝ E) (hc : IsClosed (M : Set E)) (hd : M.CoFG)
    {ε : ℝ} (he : 0 < ε) : ∃ x ∈ M, ‖x‖ = 1 ∧ ‖A x‖ < ε := by
  have hn : ¬∀ x : M, ε * ‖x‖ ≤ ‖A x‖ :=
    fun hu => h ((upper_iff A).mpr ⟨M,hc,hd,ε,he,hu⟩)
  obtain ⟨x,hx⟩ := not_forall.mp hn
  have hx' : ‖A x‖ < ε * ‖x.val‖ := lt_of_not_ge hx
  have hp : 0 < ‖x.val‖ := by
    by_contra! hle
    exact hx'.not_ge ((mul_nonpos_of_nonneg_of_nonpos he.le hle).trans (norm_nonneg _))
  refine ⟨‖x.val‖⁻¹ • x.val,M.smul_mem _ x.property,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_lt_iff₀ hp,
      mul_comm]
    exact hx'

/-- The selected sequence is normalized, weakly null and its images have
geometrically small norms. -/
theorem not_upper_sequence [SeparableSpace (StrongDual ℝ E)]
    (A : E →L[ℝ] F) (h : ¬UpperSemiFredholm A) :
    ∃ z : ℕ → E, (∀ n, ‖z n‖ = 1) ∧
      (∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (z n)) atTop (𝓝 0)) ∧
      ∀ n, ‖A (z n)‖ < (1/2 : ℝ)^n := by
  let d := denseSeq (StrongDual ℝ E)
  let p (n : ℕ) : E →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i => d i.val
  have hc (n : ℕ) : (p n).ker.CoFG := Submodule.CoFG.ker (p n).toLinearMap
  choose z hz hu ha using fun n => small_unit A h (p n).ker (p n).isClosed_ker (hc n)
    (show 0 < (1/2 : ℝ)^n by positivity)
  refine ⟨z,hu,?_,ha⟩
  intro f
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (StrongDual ℝ E)) f ε hε
  change dist f (d i) < ε at hi
  rw [dist_eq_norm] at hi
  filter_upwards [eventually_gt_atTop i] with n hn
  have he : d i (z n) = 0 := congrFun (show p n (z n) = 0 from hz n) ⟨i,hn⟩
  have hle := (f - d i).le_opNorm (z n)
  rw [sub_apply,he,sub_zero,hu n,mul_one] at hle
  rw [dist_zero_right]
  exact hle.trans_lt hi

theorem not_upper_summable [SeparableSpace (StrongDual ℝ E)]
    (A : E →L[ℝ] F) (h : ¬UpperSemiFredholm A) :
    ∃ z : ℕ → E, (∀ n, ‖z n‖ = 1) ∧
      (∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (z n)) atTop (𝓝 0)) ∧
      Summable (fun n => ‖A (z n)‖) := by
  obtain ⟨z,hz,hw,ha⟩ := not_upper_sequence A h
  exact ⟨z,hz,hw,Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (ha n).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩

end BL.Q3
