import Lean_Code.Dyadic.Stages

/-! # From estimates on individual windows to a uniform tail on every branch -/

open Filter Topology MeasureTheory Finset
open scoped BL Classical
noncomputable section
namespace BL.Q8.Stage

section
variable {P : Spec} (C : ℝ) (g : P.Space → ℕ → Cell → ℝ)
  (upper : ∀ (x : P.Space) (k : ℕ) (i : Cell), level i ∈ levels k →
    x.b i ≤ factor k (height k) * g x k i)
  (path : ∀ (x : P.Space) (k : ℕ) (t : unitInterval),
    mesh (k+1)^2 * ∑ n ∈ range (stop k), g x k (branch t n) ^ 2 ≤ C * ‖x‖^2)
include upper path

theorem branch_window (x : P.Space) (k : ℕ) (t : unitInterval) (s : Finset Cell)
    (hs : ∀ i ∈ s, level i ∈ levels k) (ht : ∀ i ∈ s, t ∈ region i) :
    ∑ i ∈ s, x.b i ^ 2 ≤ C * ‖x‖^2 * mesh k := by
  have hi : Set.InjOn level (s : Set Cell) := by
    intro i hi j hj he
    exact (branch_eq (ht i hi)).symm.trans ((congrArg (branch t) he).trans (branch_eq (ht j hj)))
  have he : s.image level ⊆ range (stop k) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_Ico.mp (hs i hi)).2
  have hm : ∑ i ∈ s, g x k i ^ 2 ≤ ∑ n ∈ range (stop k), g x k (branch t n) ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun n _ _ => sq_nonneg _))
    rw [sum_image hi]
    apply sum_le_sum
    intro i hi
    rw [show branch t (level i) = i from branch_eq (ht i hi)]
  have hw : factor k (height k)^2 ≤ mesh k * mesh (k+1)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < width k by exact_mod_cast width_pos k)
    rw [factor_sq]
    exact width_bound k
  calc
    _ ≤ ∑ i ∈ s, factor k (height k) ^ 2 * g x k i ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (x.b_nn _) (upper x k i (hs i hi)) _
    _ ≤ mesh k * mesh (k+1)^2 * (∑ n ∈ range (stop k), g x k (branch t n) ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul hw hm (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (mesh_pos k).le (sq_nonneg _))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (path x k t) (mesh_pos k).le]


theorem chain_of_windows (hC : 0 < C)
    (active : ∀ (x : P.Space) (c : Cell), x.b c ≠ 0 → c = root ∨ ∃ k, level c ∈ levels k) :
    P.Chain := by
  intro B ε _ hε
  have he := mesh_tendsto.const_mul (C * B^2 * 2)
  rw [mul_zero] at he
  obtain ⟨K,hK⟩ := (he.eventually_lt_const hε).exists
  refine ⟨first K,fun x hx t s hs => ?_⟩
  have hr : root ∉ s := fun h => (first_pos K).not_ge (hs _ h).1
  obtain ⟨r,h⟩ := collect s (fun i => x.b i ^ 2)
    fun i _ hn => active x i (fun hz => hn (by simp [hz]))
  rw [h, if_neg hr,zero_add]
  let F (k) := ∑ i ∈ s with level i ∈ levels k, x.b i ^ 2
  have eq : ∑ k ∈ r, F k = ∑ k ∈ r with K ≤ k, F k := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro k hk hn
    have hh : k < K := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hk,h⟩))
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact False.elim ((mem_Ico.mp hj).2.not_ge ((ordered hh).trans (hs _ hi).1))
  rw [eq]
  calc
    _ ≤ ∑ k ∈ r with K ≤ k, C * B^2 * mesh k := by
      refine sum_le_sum fun k _ => le_trans (branch_window C g upper path x k t _
        (fun i hi => (mem_filter.mp hi).2) (fun i hi => (hs _ (mem_filter.mp hi).1).2)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hx _) hC.le) (mesh_pos _).le
    _ ≤ _ := by
      rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (mesh_sum _ K
        (fun _ hi => (mem_filter.mp hi).2)) (by positivity)) ?_
      rw [← mul_assoc]
      exact hK.le

end
end BL.Q8.Stage
