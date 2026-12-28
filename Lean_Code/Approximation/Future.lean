import Lean_Code.Approximation.Fourier
import Lean_Code.Approximation.Product

/-!
# The level immediately after the Fourier cut

Averaging a sign gives one half. The remaining label involves the last
coordinate of the output. Its exact share is obtained from Walsh.flat.
-/

open Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace BL.A1.Fourier
local notation "L" => Weighted.H μ

variable (C : ∀ n, Codes n)

private theorem flat_prefix (n : ℕ) (t : Label (n+1)) (u : H (n+1))
    (f : Prefix (n+1) → ℝ) :
    (Fintype.card (H (n+1)) : ℝ) *
      (∑ p : Prefix (n+1), if (C (n+1)).π t (last p) = u then table C n f p ^ 2 else 0)
      = ∑ p, table C n f p ^ 2 := by
  rw [sum_append, sum_append n (fun p => table C n f p ^ 2), mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [last_append, table_append]
  rw [← sum_filter]
  exact Walsh.flat (C (n+1)) t u (row f i)

theorem next_integral (n : ℕ) (j : Rect (n+1)) (f : Prefix (n+1) → ℝ) :
    (∫ x, (B C (n+1) j).indicator (fun z => table C n f (pref (n+1) z) ^ 2) x ∂μ) =
      μ.real (B C (n+1) j) * ∫ z, table C n f (pref (n+1) z) ^ 2 ∂μ := by
  let g (p : Prefix (n+1)) := if (C (n+1)).π j.1 (last p) = j.2 then table C n f p ^ 2 else 0
  have he (ω : Ω) : (B C (n+1) j).indicator (fun z => table C n f (pref (n+1) z) ^ 2) ω =
      {w : Ω | σ C (n+1) j.1 (w (n+2)) = -1}.indicator (fun x => g (pref (n+1) x)) ω := by
    by_cases h : σ C (n+1) j.1 (ω (n+2)) = -1 <;>
      by_cases ha : (C (n+1)).π j.1 (ω (n+1)) = j.2 <;> simp [B, E, g, Set.indicator, h, ha]
  simp_rw [he]
  rw [integral_sign C (n+1) j.1 g, measureReal_B, integral_pref (n+1) g,
    integral_pref (n+1) (fun p => table C n f p ^ 2)]
  have heq : (Fintype.card (H (n+1)) : ℝ) * (∑ p, g p) =
      ∑ p, table C n f p ^ 2 := flat_prefix C n j.1 j.2 f
  rw [← heq]
  field_simp

theorem future_sq {n m : ℕ} (hm : n < m) (j : Rect m) (x : L) :
    ‖Weighted.cut μ (measurableSet_B C m j) (operator C n x)‖^2 =
      μ.real (B C m j) * ‖operator C n x‖^2 := by
  let f := (grid (n+1)).mean x
  have ha : ⇑(operator C n x) =ᵐ[μ] fun z => table C n f (pref (n+1) z) :=
    (grid (n+1)).step_ae _
  rw [cut_sq_of_ae _ _ ha, norm_sq_of_ae _ ha]
  rcases Nat.eq_or_lt_of_le hm with he | h
  · subst m
    exact next_integral C n j f
  exact integral_future C h j (fun p => table C n f p ^ 2)

theorem future {n m : ℕ} (hm : n < m) (j : Rect m) (x : L) :
    ‖Weighted.cut μ (measurableSet_B C m j) (operator C n x)‖ ≤
      Real.sqrt (μ.real (B C m j)) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [future_sq C hm, mul_pow, Real.sq_sqrt measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (contract C n x) 2)
    measureReal_nonneg

end BL.A1.Fourier

