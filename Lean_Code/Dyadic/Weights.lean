import Lean_Code.Dyadic.Weights.Lower

/-!
# Weighted finite sums over cells

All comparisons used by the local norms concern finite sets of cells.
In particular the window estimate is uniform over subsets of a window.
-/

open Finset Classical
noncomputable section
namespace BL.Q8

/-- Finite coordinates of the quadratic map. -/
def W (s : Finset Cell) (b : Cell → ℝ) : Vec :=
  ∑ c ∈ s, b c ^ 2 • weight c

def test (s : Finset Cell) (b : Cell → ℝ) : ℝ := Real.sqrt (gauge (W s b))

theorem W_nonneg (s : Finset Cell) (b : Cell → ℝ) : 0 ≤ W s b :=
  sum_nonneg fun c _ => smul_nonneg (sq_nonneg _) (weight_nonneg c)

theorem test_nonneg (s : Finset Cell) (b : Cell → ℝ) : 0 ≤ test s b := Real.sqrt_nonneg _

@[simp] theorem test_sq (s : Finset Cell) (b : Cell → ℝ) : test s b ^ 2 = gauge (W s b) :=
  Real.sq_sqrt (gauge_nonneg _)

@[simp] theorem W_zero (s : Finset Cell) : W s 0 = 0 := by simp [W]
@[simp] theorem test_zero (s : Finset Cell) : test s 0 = 0 := by simp [test]

theorem W_mono {s t : Finset Cell} {a b : Cell → ℝ} (hst : s ⊆ t)
    (h : ∀ c ∈ s, |a c| ≤ |b c|) : W s a ≤ W t b := by
  refine (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun c => b c ^ 2 • weight c)
    hst (fun c _ _ => smul_nonneg (sq_nonneg _) (weight_nonneg c))))
  exact sum_le_sum fun c hc => smul_le_smul_of_nonneg_right
    (sq_le_sq.mpr (h c hc)) (weight_nonneg c)

theorem W_subset {s t : Finset Cell} (hst : s ⊆ t) (b : Cell → ℝ) : W s b ≤ W t b :=
  W_mono hst (fun _ _ => le_rfl)

theorem test_mono {s t : Finset Cell} {a b : Cell → ℝ} (hst : s ⊆ t)
    (h : ∀ c ∈ s, |a c| ≤ |b c|) : test s a ≤ test t b :=
  Real.sqrt_le_sqrt (gauge_mono (W_nonneg _ _) (W_mono hst h))

theorem test_subset {s t : Finset Cell} (hst : s ⊆ t) (b : Cell → ℝ) :
    test s b ≤ test t b := test_mono hst (fun _ _ => le_rfl)

theorem W_upper (s : Finset Cell) (b : Cell → ℝ) :
    gauge (W s b) ≤ ∑ c ∈ s, b c ^ 2 := by
  refine (gauge_sum ..).trans (sum_le_sum fun c _ => ?_)
  rw [gauge_smul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (weight_bound _)

theorem W_supp {s : Finset Cell} {b : Cell → ℝ} {k : ℕ} (h : k ∈ (W s b).support) :
    ∃ c ∈ s, k ∈ (weight c).support := by
  obtain ⟨c,hc,hk⟩ := mem_biUnion.mp (Finsupp.support_finsetSum h)
  exact ⟨c,hc,Finsupp.support_smul hk⟩

theorem W_disjoint {s t : Finset Cell} (a b : Cell → ℝ) (hst : Disjoint s t) :
    Disjoint (W s a).support (W t b).support := by
  apply disjoint_left.mpr
  intro k hk hk'
  obtain ⟨c,hc,hu⟩ := W_supp hk
  obtain ⟨d,hd,hv⟩ := W_supp hk'
  exact disjoint_left.mp (weight_disjoint (show c ≠ d from
    fun h => disjoint_left.mp hst hc (h.symm ▸ hd))) hu hv

theorem W_before {s t : Finset Cell} (a b : Cell → ℝ)
    (hst : ∀ c ∈ s, ∀ d ∈ t, key c < key d) : Before (W s a) (W t b) := by
  intro i hi j hj
  obtain ⟨c,hc,hi⟩ := W_supp hi
  obtain ⟨d,hd,hj⟩ := W_supp hj
  exact weight_before (hst c hc d hd) _ hi _ hj

theorem W_cells_before {s t : Finset ℕ} (a b : Cell → ℝ)
    (hst : ∀ i ∈ s, ∀ j ∈ t, i < j) : Before (W (cells s) a) (W (cells t) b) :=
  W_before a b fun _ hc _ hd => key_lt_of_level_lt
    (hst _ (mem_cells.mp hc) _ (mem_cells.mp hd))

theorem W_group (s : Finset Cell) (j : ℕ) (h : ∀ c ∈ s, group c.1 = j)
    (b : Cell → ℝ) : ∑ c ∈ s, b c ^ 2 ≤ 2 * gauge (W s b) := by
  have he := weight_lower_group s j h (fun c => b c ^ 2)
  simpa only [W, abs_pow, sq_abs] using he

theorem window (m : ℕ) (s : Finset Cell)
    (h : ∀ c ∈ s, m ≤ c.1 ∧ c.1 < 2*m) (b : Cell → ℝ) :
    ∑ c ∈ s, b c ^ 2 ≤ 4 * gauge (W s b) := by
  have part (t : Finset Cell) (j : ℕ) (ht : t ⊆ s) (hj : ∀ c ∈ t, group c.1 = j) :
      ∑ c ∈ t, b c ^ 2 ≤ 2 * gauge (W s b) :=
    (W_group t j hj b).trans (mul_le_mul_of_nonneg_left
      (gauge_mono (W_nonneg _ _) (W_subset ht b)) (by norm_num))
  let p (c : Cell) := group c.1 = group m
  have h₁ := part (s.filter p) (group m) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have h₂ := part (s.filter (fun c => ¬ p c)) (group m+1) (filter_subset _ _) (by
    intro c hc
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    exact (group_window (h _ hc).1 (h _ hc).2).resolve_left hn)
  rw [← sum_filter_add_sum_filter_not s p]
  linarith

theorem window_cells (m : ℕ) (b : Cell → ℝ) :
    ∑ c ∈ cells (Ico m (2*m)), b c ^ 2 ≤ 4 * test (cells (Ico m (2*m))) b ^ 2 := by
  rw [test_sq]
  exact window _ _ (fun c hc => mem_Ico.mp (mem_cells.mp hc)) _

end BL.Q8
end
