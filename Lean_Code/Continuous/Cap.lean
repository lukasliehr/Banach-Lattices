import Mathlib

/-!
For a positive sequence, take the lattice supremum of all sums of at most
`k` terms among the first `n` terms. The increments are dominated by the
new term. Their error is at most the preceding supremum divided by `k`.
This argument only needs finite suprema.
-/

namespace BL.Q7

open Finset

private def selections (k n : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun s => s.card ≤ k

private theorem mem_selections {k n : ℕ} {s : Finset ℕ} :
    s ∈ selections k n ↔ s ⊆ range n ∧ s.card ≤ k := by
  rw [selections, mem_filter, mem_powerset]

private theorem selections_nonempty (k n : ℕ) : (selections k n).Nonempty :=
  ⟨∅, mem_selections.mpr ⟨empty_subset _, by simp⟩⟩

section Order

variable {X : Type*} [NormedAddCommGroup X] [Lattice X]

private noncomputable def largestSum (y : ℕ → X) (k n : ℕ) : X :=
  (selections k n).sup' (selections_nonempty k n) fun s => ∑ i ∈ s, y i

private theorem sum_le_largestSum (y : ℕ → X) {k n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range n) (hcard : s.card ≤ k) :
    ∑ i ∈ s, y i ≤ largestSum y k n :=
  le_sup' (fun s : Finset ℕ => ∑ i ∈ s, y i) (mem_selections.mpr ⟨hs, hcard⟩)

private theorem largestSum_le {y : ℕ → X} {k n : ℕ} {b : X}
    (h : ∀ s : Finset ℕ, s ⊆ range n → s.card ≤ k → ∑ i ∈ s, y i ≤ b) :
    largestSum y k n ≤ b :=
  sup'_le _ _ fun s hs => (mem_selections.mp hs).elim (h s)

private theorem largestSum_nonneg (y : ℕ → X) (k n : ℕ) :
    0 ≤ largestSum y k n := by
  simpa only [sum_empty] using
    sum_le_largestSum y (empty_subset (range n)) (by simp : (∅ : Finset ℕ).card ≤ k)

private theorem largestSum_step (y : ℕ → X) (k n : ℕ) :
    largestSum y k n ≤ largestSum y k (n + 1) := by
  apply largestSum_le
  intro s hs hcard
  exact sum_le_largestSum y (hs.trans (range_mono (Nat.le_succ n))) hcard

private theorem insert_le_largestSum (y : ℕ → X) {k n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range n) (hcard : s.card < k) :
    y n + ∑ i ∈ s, y i ≤ largestSum y k (n + 1) := by
  have hn : n ∉ s := fun hn => notMem_range_self (hs hn)
  rw [← sum_insert hn]
  exact sum_le_largestSum y
    (insert_subset_iff.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),
      hs.trans (range_mono (Nat.le_succ n))⟩)
    (by rw [card_insert_of_notMem hn]; exact hcard)

variable [IsOrderedAddMonoid X]

private theorem largestSum_step_le (y : ℕ → X) (hy : ∀ i, 0 ≤ y i) (k n : ℕ) :
    largestSum y k (n + 1) ≤ largestSum y k n + y n := by
  apply largestSum_le
  intro s hs hcard
  have hes : s.erase n ⊆ range n := by
    intro i hi
    obtain ⟨hne, his⟩ := mem_erase.mp hi
    have hlt := mem_range.mp (hs his)
    exact mem_range.mpr (by omega)
  have he := sum_le_largestSum y hes (card_erase_le.trans hcard)
  by_cases hn : n ∈ s
  · rw [← s.sum_erase_add y hn]
    exact add_le_add_left he _
  · rw [erase_eq_of_notMem hn] at he
    exact he.trans (le_add_of_nonneg_right (hy n))

/-- When all slots are occupied, exchange each old entry for the new entry
and sum the resulting bounds. -/
private theorem exchange_bound (y : ℕ → X) {k n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range n) (hcard : s.card ≤ k) :
    k • (y n + ∑ i ∈ s, y i) ≤ k • largestSum y k (n + 1) + largestSum y k n := by
  rcases hcard.eq_or_lt with h | h
  · have hsum : ∑ _i ∈ s, (y n + ∑ j ∈ s, y j) ≤
        ∑ i ∈ s, (largestSum y k (n + 1) + y i) := by
      apply sum_le_sum
      intro i hi
      have he := insert_le_largestSum y ((erase_subset i s).trans hs)
        ((card_erase_lt_of_mem hi).trans_le hcard)
      rw [← s.sum_erase_add y hi, ← add_assoc]
      exact add_le_add_left he _
    rw [sum_const, sum_add_distrib, sum_const, h] at hsum
    exact hsum.trans (add_le_add_right (sum_le_largestSum y hs hcard) _)
  · exact (nsmul_le_nsmul_right (insert_le_largestSum y hs h) k).trans
      (le_add_of_nonneg_right (largestSum_nonneg y k n))

variable [NormedSpace ℝ X] [PosSMulMono ℝ X]

private theorem error_le_average (y : ℕ → X) {k : ℕ} (hk : 0 < (k : ℝ)) (n : ℕ) :
    y n - (largestSum y k (n + 1) - largestSum y k n) ≤
      (k : ℝ)⁻¹ • largestSum y k n := by
  have h : largestSum y k n ≤
      largestSum y k (n + 1) + (k : ℝ)⁻¹ • largestSum y k n - y n := by
    apply largestSum_le
    intro s hs hcard
    rw [le_sub_iff_add_le']
    have hex := exchange_bound y hs hcard
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hex
    have hdiv := smul_le_smul_of_nonneg_left hex (inv_nonneg.mpr hk.le)
    rw [inv_smul_smul₀ hk.ne', smul_add, inv_smul_smul₀ hk.ne'] at hdiv
    exact hdiv
  rw [show y n - (largestSum y k (n + 1) - largestSum y k n) =
    y n + largestSum y k n - largestSum y k (n + 1) by abel, sub_le_iff_le_add']
  exact le_sub_iff_add_le'.mp h

end Order

private theorem choose_count (C ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < (k : ℝ) ∧ Real.sqrt k * (2 * C) ≤ (k : ℝ) * ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * C / ε) ^ 2)
  have hk' : 0 < (k : ℝ) := lt_of_le_of_lt (sq_nonneg _) hk
  have h : 2 * C ≤ Real.sqrt k * ε := by
    apply (div_le_iff₀ hε).mp
    have hs := Real.sqrt_le_sqrt hk.le
    rw [Real.sqrt_sq_eq_abs] at hs
    exact (le_abs_self _).trans hs
  refine ⟨k, hk', ?_⟩
  calc
    Real.sqrt k * (2 * C) ≤ Real.sqrt k * (Real.sqrt k * ε) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = (k : ℝ) * ε := by rw [← mul_assoc, Real.mul_self_sqrt hk'.le]

/-- Approximate a sequence truncated at a fixed positive vector by positive
increments with order-bounded partial sums. The square-function hypothesis
may use a different dominating vector for each initial segment. -/
theorem cap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (v : ℕ → X) (C : ℝ)
    (hv : ∀ n : ℕ, ∃ w : X, 0 ≤ w ∧ ‖w‖ ≤ 2 * C ∧
      ∀ s : Finset ℕ, s ⊆ Finset.range n → ∑ i ∈ s, |v i| ≤ Real.sqrt s.card • w)
    (u : X) (hu : 0 ≤ u) (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ → X) (w : X), (∀ n, 0 ≤ d n) ∧
      (∀ n : ℕ, ∑ i ∈ Finset.range n, d i ≤ w) ∧
      ∀ n, ‖(|v n| ⊓ u) - d n‖ ≤ ε := by
  obtain ⟨k, hk, hkε⟩ := choose_count C ε hε
  let y : ℕ → X := fun i => |v i| ⊓ u
  have hy : ∀ i, 0 ≤ y i := fun i => le_inf (abs_nonneg _) hu
  refine ⟨fun n => largestSum y k (n + 1) - largestSum y k n, k • u,
    fun n => sub_nonneg.mpr (largestSum_step y k n), ?_, ?_⟩
  · intro n
    rw [sum_range_sub (largestSum y k)]
    refine (sub_le_self _ (largestSum_nonneg y k 0)).trans ?_
    apply largestSum_le
    intro s _ hcard
    exact (sum_le_card_nsmul s y u fun _ _ => inf_le_right).trans
      (nsmul_le_nsmul_left hu hcard)
  · intro n
    obtain ⟨w, hw, hnorm, hsum⟩ := hv n
    have hz : largestSum y k n ≤ Real.sqrt k • w := by
      apply largestSum_le
      intro s hs hcard
      calc
        ∑ i ∈ s, y i ≤ ∑ i ∈ s, |v i| := sum_le_sum fun _ _ => inf_le_left
        _ ≤ Real.sqrt s.card • w := hsum s hs
        _ ≤ Real.sqrt k • w := smul_le_smul_of_nonneg_right
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard)) hw
    have hpos : 0 ≤ y n - (largestSum y k (n + 1) - largestSum y k n) :=
      sub_nonneg.mpr (sub_le_iff_le_add'.mpr (largestSum_step_le y hy k n))
    have herr := (error_le_average y hk n).trans
      (smul_le_smul_of_nonneg_left hz (inv_nonneg.mpr hk.le))
    refine (norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg hpos).le.trans (herr.trans (le_abs_self _)))).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_le_iff₀ hk]
    exact (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans hkε

end BL.Q7
