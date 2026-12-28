import Lean_Code.Approximation.Multiplier

/-! # Equidistribution of the squared output on every label fiber -/

open Finset
noncomputable section
namespace BL.A1.Walsh

variable {n : ℕ}

theorem weight_vanish (c : Codes n) {a : G n} (ha : d n / 128 < c.length a) :
    weight c a = 0 := by
  have hd : 0 < d n := by unfold d; positivity
  have hd' : (0 : ℝ) < d n := by exact_mod_cast hd
  have hl : (d n : ℝ) ≤ c.length a * (128 : ℝ) := by
    exact_mod_cast (show d n ≤ c.length a * 128 by omega)
  apply max_eq_right
  rw [sub_nonpos, ← mul_div_assoc, le_div_iff₀ hd', one_mul]
  exact hl

/-- Two active frequencies cannot sum to a nontrivial label character. -/
theorem high_zero (c : Codes n) (t : Label n) {η : H n} (hη : η ≠ 0)
    (f : G n → ℝ) :
    ∑ x, transform c f x ^ 2 * χ (c.dual t η) x = 0 := by
  let g := fun a => weight c a * coeff f a
  change ∑ x, synth g x ^ 2 * χ (c.dual t η) x = _
  calc
    _ = ∑ a, ∑ b, (g a * g b) * ∑ x, χ (a+b) x * χ (c.dual t η) x := by
      simp only [synth, sq, sum_mul, mul_sum, add_left]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun x _ => by ring
    _ = 0 := by
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      rw [orth]
      split
      next he =>
        have hh := c.high t η hη
        rw [← he] at hh
        have h := c.length_add a b
        rcases (show d n / 128 < c.length a ∨ d n / 128 < c.length b from by omega) with ha | hb
        · simp [g, weight_vanish c ha]
        · simp [g, weight_vanish c hb]
      next => simp

theorem fiber_indicator (c : Codes n) (t : Label n) (u : H n) (x : G n) :
    (if c.π t x = u then (Fintype.card (H n) : ℝ) else 0) =
      ∑ η, χ η u * χ (c.dual t η) x := by
  have he (η : H n) : χ (c.dual t η) x = χ η (c.π t x) := by
    rw [χ, c.adjoint, χ]
  simp_rw [he, comm _ u, comm _ (c.π t x)]
  rw [orth]
  simp [eq_comm]

/-- At every label the fraction of total squared mass is exactly
the reciprocal of the number of labels. -/
theorem flat (c : Codes n) (t : Label n) (u : H n) (f : G n → ℝ) :
    (Fintype.card (H n) : ℝ) * (∑ x with c.π t x = u, transform c f x ^ 2) =
      ∑ x, transform c f x ^ 2 := by
  rw [sum_filter, mul_sum]
  calc
    _ = ∑ x, (transform c f x ^ 2) *
        (if c.π t x = u then (Fintype.card (H n) : ℝ) else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> simp [mul_comm]
    _ = ∑ η, χ η u * ∑ x, transform c f x ^ 2 * χ (c.dual t η) x := by
      simp_rw [fiber_indicator c, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun η _ => sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_eq_single (0 : H n)]
      · simp
      · intro η _ hη
        rw [high_zero c t hη, mul_zero]
      · simp

end BL.A1.Walsh

