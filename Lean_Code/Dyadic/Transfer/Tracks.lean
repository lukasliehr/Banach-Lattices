import Lean_Code.Dyadic.Transfer.Error

/-! # Summable budgets give a multiplicative two-sided comparison -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8.Transfer

def budget (a : ℝ) (i : ℕ) := a / 8 * (1/2 : ℝ)^i

theorem budget_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < budget a i :=
  by unfold budget; positivity

theorem budget_small {a : ℝ} (ha : 0 < a) (i : ℕ) : budget a i ≤ a / 2 :=
  (mul_le_of_le_one_right (by positivity : 0 ≤ a/8)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := i))).trans (by linarith)

theorem weighted_budget (a : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i ∈ s, |c i| * (a/2) ≤ M) :
    ∑ i ∈ s, |c i| * budget a i ≤ M/2 := by
  have hp := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he := hp.sum_le_tsum s (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at he
  calc
    _ ≤ ∑ i ∈ s, M / 4 * (1/2 : ℝ)^i := by
      refine sum_le_sum fun i hi => ?_
      unfold budget
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [h i hi]) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ M/4)).trans_eq (by ring)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (P : Profile X) (x : ℕ → X) (F : ℕ → Finset Cell)

def Ordered (F : ℕ → Finset Cell) : Prop :=
  ∀ i j, i < j → ∀ c ∈ F i, ∀ d ∈ F j, c.1 < d.1

theorem Ordered.disjoint {F : ℕ → Finset Cell} (hf : Ordered F) {s : Finset ℕ} :
    (s : Set ℕ).PairwiseDisjoint F := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro c hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt_irrefl _ (hf i j h c hi c hj)
  · exact lt_irrefl _ (hf j i h c hj c hi)

theorem tracks {a B : ℝ} (ha : 0 < a) (hx : ∀ i, a ≤ ‖x i‖ ∧ ‖x i‖ ≤ B)
    (hf : Ordered F) (ho : ∀ i, Omitted P (x i) (F i) (budget a i)) :
    Tracks x (retained P x F) := by
  have hp : Positive (retained P x F) := fun i => W_nonneg _ _
  have hb : Blocks (retained P x F) := fun i j hij =>
    W_before _ _ fun c hc d hd => key_lt_of_level_lt (hf i j hij c hc d hd)
  have hlow (i : ℕ) : (a/2)^2 ≤ gauge (retained P x F i) := by
    have hl := (hx i).1.trans (ho i).norm_le
    have ht : a / 2 ≤ test (F i) (P.b (x i)) := by linarith [budget_small ha i]
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans_eq (test_sq _ _)
  have hu (i : ℕ) : gauge (retained P x F i) ≤ B^2 :=
    (test_sq (F i) (P.b (x i))).ge.trans
      (pow_le_pow_left₀ (test_nonneg ..) ((P.test_le _ _).trans (hx i).2) 2)
  have hh (s : Finset ℕ) (c : ℕ → ℝ) :
      ‖∑ i ∈ s, c i • x i‖^2 ≤ 4 * gauge (∑ i ∈ s, c i ^ 2 • retained P x F i) ∧
      gauge (∑ i ∈ s, c i ^ 2 • retained P x F i) ≤ 4 * ‖∑ i ∈ s, c i • x i‖^2 := by
    let M := test (s.biUnion F) (main P x F s c)
    have hm : 0 ≤ M := test_nonneg _ _
    have hs : M^2 = gauge (∑ i ∈ s, c i ^ 2 • retained P x F i) :=
      main_square P x F s c hf.disjoint
    have hc (i) (hi : i ∈ s) : |c i| * (a / 2) ≤ M := by
      apply (sq_le_sq₀ (by positivity) hm).mp
      rw [hs,mul_pow,sq_abs]
      have hp' (j) (_ : j ∈ s) : 0 ≤ c j ^ 2 • retained P x F j :=
        smul_nonneg (sq_nonneg _) (hp j)
      have h := gauge_mono (hp' i hi) (single_le_sum hp' hi)
      rw [gauge_smul,abs_of_nonneg (sq_nonneg _)] at h
      exact (mul_le_mul_of_nonneg_left (hlow i) (sq_nonneg _)).trans h
    have he : |‖∑ i ∈ s, c i • x i‖ - M| ≤ M / 2 :=
      (error P x F s c _ hf.disjoint ho).trans (weighted_budget a s c hm hc)
    rw [← hs]
    obtain ⟨hl,hu⟩ := abs_le.mp he
    constructor
    · have h := pow_le_pow_left₀ (norm_nonneg (∑ i ∈ s, c i • x i))
        (show ‖∑ i ∈ s, c i • x i‖ ≤ 2*M by linarith) 2
      linarith
    · have h := pow_le_pow_left₀ hm (show M ≤ 2*‖∑ i ∈ s, c i • x i‖ by linarith) 2
      linarith
  exact ⟨hp,hb,⟨_,by positivity,hlow⟩,⟨_,hu⟩,fun s c => (hh s c).1,fun s c => (hh s c).2⟩

end BL.Q8.Transfer
end
