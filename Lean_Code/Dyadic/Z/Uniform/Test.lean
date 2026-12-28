import Lean_Code.Dyadic.Stages
import Lean_Code.Dyadic.Averages.Early

/-! # Summing the excess above the local contribution

The late transform is bounded pointwise by a constant times the input
reading. Only the positive excess needs the square sum estimate.
-/

open Finset
open scoped Classical
noncomputable section
namespace BL.Q6.Uniform
open Q8 Q8.Stage Q8.Spec Q8.Spec.Space

variable {P : Spec}

def excess (x y : P.Space) (c : Cell) := max (y.b c - 100 * x.b c) 0

lemma excess_nn (x y : P.Space) (c : Cell) : 0 ≤ excess x y c := le_max_right _ _

lemma excess_le (x y : P.Space) (c : Cell) : excess x y c ≤ y.b c :=
  max_le (sub_le_self _ (mul_nonneg (by norm_num) (x.b_nn _))) (y.b_nn _)

lemma excess_norm (x y : P.Space) (hb : ∀ t, test t (excess x y) ≤ 201 * ‖x‖) :
    ‖y‖ ≤ 301 * ‖x‖ := by
  apply norm_le_of_test
  intro t
  have he (c : Cell) (_ : c ∈ t) : |y.b c| ≤ |(excess x y + (100:ℝ) • x.b) c| := by
    rw [abs_of_nonneg (y.b_nn c), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
  refine (test_mono Subset.rfl he).trans ((test_add _ _ _).trans ?_)
  rw [test_smul,abs_of_pos (by norm_num : (0:ℝ) < 100)]
  linarith only [hb t, x.test_le t]

lemma square_sum (s : Finset ℕ) (d : ℕ → ℝ) (hd : ∑ m ∈ s, d m ^ 2 ≤ 8)
    (u : Cell → ℝ) (M : ℝ) (hM : 0 ≤ M) (hroot : |u root| ≤ 200 * M)
    (hoff : ∀ c, u c ≠ 0 → c = root ∨ ∃ k, level c ∈ levels k)
    (hstep : ∀ k n, n ∈ levels k → ∑ i : Node n, u ⟨n,i⟩ ^ 2 ≤
      factor k (mesh k) ^ 2 * (2 * M * (∑ m ∈ s with m < k, |d m| / mesh (m+1))) ^ 2)
    (t : Finset Cell) : test t u ≤ 201 * M := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (W_upper t u).trans ?_⟩
  obtain ⟨r,he⟩ := collect t (fun c => u c ^ 2) (fun c _ hc => hoff c fun hu => by simp [hu] at hc)
  rw [he]
  have hr : (if root ∈ t then u root ^ 2 else 0) ≤ (200 * M) ^ 2 := by
    split
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hroot 2
    · exact sq_nonneg _
  have hs (k : ℕ) : ∑ i ∈ t with level i ∈ levels k, u i ^ 2 ≤ (2 * M) ^ 2 *
      (mesh k * ∑ m ∈ s with m < k, |d m| / mesh (m+1)) ^ 2 := by
    refine le_trans (b := ∑ i ∈ cells (levels k), u i ^ 2)
      (sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_cells.mpr (mem_filter.mp hi).2)
        (fun _ _ _ => sq_nonneg _)) ?_
    exact (sum_window k u _ _ (hstep k)).trans_eq (by ring)
  refine le_trans (add_le_add hr (sum_le_sum (fun k _ => hs k))) ?_
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (early s d hd r) (sq_nonneg (2 * M))
  nlinarith only [hh,sq_nonneg M]


theorem norm_bound (s : Finset ℕ) (d : ℕ → ℝ) (hd : ∑ m ∈ s, d m ^ 2 ≤ 8)
    (x y : P.Space) (hroot : y.b root ≤ 200 * ‖x‖)
    (hoff : ∀ c, y.b c ≠ 0 → c = root ∨ ∃ k, level c ∈ levels k)
    (hstep : ∀ k n, n ∈ levels k →
      ∑ i : Node n, excess x y ⟨n,i⟩ ^ 2 ≤
        factor k (mesh k) ^ 2 * (2 * ‖x‖ * (∑ m ∈ s with m < k, |d m| / mesh (m+1))) ^ 2) :
    ‖y‖ ≤ 301 * ‖x‖ := by
  apply excess_norm x y
  refine square_sum s d hd _ _ (norm_nonneg _) ?_ ?_ hstep
  · rw [abs_of_nonneg (excess_nn ..)]
    exact (excess_le ..).trans hroot
  intro c hc
  exact hoff c ((lt_of_le_of_ne (excess_nn x y c) (Ne.symm hc)).trans_le (excess_le ..)).ne'

end BL.Q6.Uniform
end
