import Lean_Code.Dyadic.Partition.Geometry

/-! # Square summation of the early terms in the sparse dyadic transform -/

open Finset
noncomputable section

namespace BL.Q6
open BL.Q8

namespace Early

variable (s : Finset ℕ) (d : ℕ → ℝ)

def input (k : ℕ) : ℝ := if k ∈ s then |d k| else 0

def output (k : ℕ) : ℝ := mesh k * ∑ m ∈ s with m < k, |d m| / mesh (m+1)

theorem start : output s d 0 = 0 := by simp [output]

theorem recurrence (k : ℕ) :
    output s d (k+1) = output s d k / 2 + input s d k := by
  let f (m : ℕ) := |d m| / mesh (m+1)
  have he : ∑ m ∈ s with m < k+1, f m =
      (∑ m ∈ s with m < k, f m) + input s d k / mesh (k+1) := by
    have hu : ∑ m ∈ s, (if m = k then f m else 0) = input s d k / mesh (k+1) := by
      rw [sum_ite_eq']
      unfold input
      split
      · rfl
      · exact (zero_div _).symm
    rw [← hu,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    split_ifs <;> first | omega | simp_all only [add_zero,zero_add]
  unfold output
  rw [he,mul_add,mul_div_cancel₀ _ (mesh_pos _).ne',mesh_succ]
  ring

theorem step (k : ℕ) :
    (output s d (k+1)^2 - output s d k ^ 2) + output s d k ^ 2 / 2
      ≤ 2 * input s d k ^ 2 := by
  rw [recurrence]
  nlinarith only [sq_nonneg (output s d k / 2 - input s d k)]

theorem estimate (n : ℕ) :
    ∑ k ∈ range n, output s d k ^ 2 ≤ 4 * ∑ m ∈ s, d m ^ 2 := by
  have hh := sum_le_sum (s := range n) fun i _ => step s d i
  rw [sum_add_distrib,Finset.sum_range_sub (fun k => output s d k ^ 2),start,
    ← sum_div,← mul_sum] at hh
  have he : ∑ m ∈ range n, input s d m ^ 2 ≤ ∑ m ∈ s, d m ^ 2 := by
    simp only [input,ite_pow,sq_abs,zero_pow (by decide : 2 ≠ 0),← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
      (fun _ _ _ => sq_nonneg _)
  linarith only [he,hh,sq_nonneg (output s d n)]

end Early

/-- The exponentially weighted sum of earlier coefficients has square
sum at most four times the original square sum. -/
theorem early (s : Finset ℕ) (d : ℕ → ℝ) (hd : ∑ m ∈ s, d m ^ 2 ≤ 8) (r : Finset ℕ) :
    ∑ k ∈ r, (mesh k * ∑ m ∈ s with m < k, |d m| / mesh (m+1)) ^ 2 ≤ 32 := by
  let n := r.sup id + 1
  have hr : r ⊆ range n := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  exact (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => sq_nonneg _)).trans
    ((Early.estimate s d n).trans (by linarith))

end BL.Q6
