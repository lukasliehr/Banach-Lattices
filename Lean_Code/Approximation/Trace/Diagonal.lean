import Lean_Code.Approximation.Compact
import Lean_Code.Approximation.Trace.Levels

/-!
# Compact diagonal estimates

Uniform signed-sum bounds control the norm of the diagonal as a linear
functional of the test operator. Small individual cell functionals then
give a vanishing diagonal on rank one, finite rank and finally compact maps.
-/

open Filter Topology

namespace BL.A1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem update_sum {ι : Type*} [DecidableEq ι] {j : ι} {s : Finset ι}
    (hj : j ∉ s) (a : ι → ℝ) (c : ℝ) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (z : ι → Y) :
    ∑ i ∈ insert j s, Function.update a j c i • z i =
      c • z j + ∑ i ∈ s, a i • z i := by
  rw [Finset.sum_insert hj, Function.update_self]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi))]

/-- Add one common sign to both factors and average the two choices.
Induction removes every cross term. -/
private theorem signed_diagonal_aux {ι : Type*} (s : Finset ι) (u : ι → X)
    (f : ι → X →L[ℝ] ℝ) (S : X →L[ℝ] X) (M : ℝ)
    (x : X) (g : X →L[ℝ] ℝ)
    (h : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) →
      |(g + ∑ i ∈ s, a i • f i) (S (x + ∑ i ∈ s, a i • u i))| ≤ M) :
    |g (S x) + ∑ i ∈ s, f i (S (u i))| ≤ M := by
  classical
  induction s using Finset.induction_on generalizing x g with
  | empty => simpa using h (fun _ => 0) (by simp)
  | @insert j s hj ih =>
    have step (c : ℝ) (hc : |c| ≤ 1) :
        |(g + c • f j) (S (x + c • u j)) + ∑ i ∈ s, f i (S (u i))| ≤ M := by
      apply ih
      intro a ha
      have ha' (i) : |Function.update a j c i| ≤ 1 := by
        by_cases hi : i = j
        · simpa [hi] using hc
        · simpa [Function.update_of_ne hi] using ha i
      simpa only [update_sum hj a c f, update_sum hj a c u, ← add_assoc] using h _ ha'
    have h₁ := step 1 (by simp)
    have h₂ := step (-1) (by simp)
    simp only [one_smul, neg_smul, add_apply, smul_apply,
      smul_eq_mul, neg_one_mul, map_add, map_neg] at h₁ h₂
    rw [Finset.sum_insert hj]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2])

theorem signed_diagonal_bound {ι : Type*} [Fintype ι] (u : ι → X)
    (f : ι → X →L[ℝ] ℝ) {C B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → ‖∑ i, a i • u i‖ ≤ C)
    (hf : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → ‖∑ i, a i • f i‖ ≤ B)
    (S : X →L[ℝ] X) : |∑ i, f i (S (u i))| ≤ B * C * ‖S‖ := by
  have h (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
      |(0 + ∑ i, a i • f i) (S (0 + ∑ i, a i • u i))| ≤ B * C * ‖S‖ := by
    rw [zero_add, zero_add, ← Real.norm_eq_abs]
    refine ((∑ i, a i • f i).le_of_opNorm_le (hf a ha) _).trans ?_
    rw [mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_left (S.le_opNorm_of_le (hu a ha)) hB
  simpa using signed_diagonal_aux Finset.univ u f S _ 0 0 h

private theorem abs_sum_evaluations {ι : Type*} [Fintype ι] (u : ι → X)
    {C : ℝ} (hu : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → ‖∑ i, a i • u i‖ ≤ C)
    (f : X →L[ℝ] ℝ) : ∑ i, |f (u i)| ≤ ‖f‖ * C := by
  let a := fun i => if f (u i) < 0 then (-1 : ℝ) else 1
  have ha (i) : |a i| ≤ 1 := by unfold a; split <;> norm_num
  have he (i) : |f (u i)| = f (a i • u i) := by
    rw [map_smul, smul_eq_mul]
    unfold a
    split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (not_lt.mp h)]
  simp_rw [he]
  rw [← map_sum]
  exact (Real.le_norm_self _).trans (f.le_opNorm_of_le (hu a ha))

namespace Levels

variable [PartialOrder X] {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (D : Levels X I J)

/-- Rank-one vanishing extends to all finite-rank maps. -/
theorem finite_rank_diagonal
    (hr : ∀ (f : X →L[ℝ] ℝ) (x : X),
      Tendsto (fun n => D.diagonal n (f.smulRight x)) atTop (𝓝 0))
    (S : X →L[ℝ] X) (hfin : FiniteDimensional ℝ (LinearMap.range S.toLinearMap)) :
    Tendsto (fun n => D.diagonal n S) atTop (𝓝 0) := by
  obtain ⟨k, f, u, rfl⟩ := A2.finite_rank_expansion S hfin
  have he (n) : D.diagonal n (∑ i, (f i).smulRight (u i)) =
      ∑ i, D.diagonal n ((f i).smulRight (u i)) := by
    simp_rw [← D.pair_partition, A2.Representation.pair_sum]
  simp_rw [he]
  simpa using tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun i _ => hr (f i) (u i))

/-- The diagonal vanishes on compact operators by operator-norm approximation. -/
theorem vanishes_of_rank_one {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x))
    {M : ℝ} (hb : ∀ (n : ℕ) S, |D.diagonal n S| ≤ M * ‖S‖)
    (hr : ∀ (f : X →L[ℝ] ℝ) (x : X),
      Tendsto (fun n => D.diagonal n (f.smulRight x)) atTop (𝓝 0)) :
    D.Vanishes := by
  intro S hS
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hlim : Tendsto (fun j => M * ‖(R j).comp S - S‖) l (𝓝 0) := by
    simpa using ((contractions_compact_comp hc hpt S hS).sub
      (tendsto_const_nhds (x := S))).norm.const_mul M
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  have hfinite : FiniteDimensional ℝ (LinearMap.range ((R j).comp S).toLinearMap) := by
    let := hfin j
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (R j).toLinearMap)
    rintro _ ⟨x, rfl⟩
    exact ⟨S x, rfl⟩
  have ht := D.finite_rank_diagonal hr _ hfinite
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn
  have hdiff := (hb n ((R j).comp S - S)).trans_lt hj
  rw [← D.pair_partition, A2.Representation.pair_sub, D.pair_partition,
      D.pair_partition] at hdiff
  rw [Real.dist_eq, sub_zero] at hn ⊢
  exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp hn).1, (abs_lt.mp hn).2,
    (abs_lt.mp hdiff).1, (abs_lt.mp hdiff).2])

/-- Signed partition sums and a common null bound on the cell functionals
give the compact diagonal condition appearing in the drop argument. -/
theorem compact_diagonal {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x))
    {C B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n (a : I n → ℝ), (∀ i, |a i| ≤ 1) → ‖∑ i, a i • D.cell n i‖ ≤ C)
    (hf : ∀ n (a : I n → ℝ), (∀ i, |a i| ≤ 1) → ‖∑ i, a i • D.integral n i‖ ≤ B)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hcell : ∀ n i, ‖D.integral n i‖ ≤ b n) : D.Vanishes := by
  apply D.vanishes_of_rank_one hfin hc hpt (M := B * C)
    (fun n => signed_diagonal_bound _ _ hB (hu n) (hf n))
  intro f x
  have hlim : Tendsto (fun n => (‖f‖ * C) * (b n * ‖x‖)) atTop (𝓝 0) := by
    simpa using (hb0.mul_const ‖x‖).const_mul (‖f‖ * C)
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs, diagonal]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |f (D.cell n i)| * (b n * ‖x‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, abs_mul,
        ← Real.norm_eq_abs (D.integral n i x)]
      exact mul_le_mul_of_nonneg_left ((D.integral n i).le_of_opNorm_le (hcell n i) x)
        (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (abs_sum_evaluations _ (hu n) f)
        (mul_nonneg (hb n) (norm_nonneg _))

end Levels
end BL.A1
