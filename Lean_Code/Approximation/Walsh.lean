import Lean_Code.Approximation.Codes.Defs

/-!
# Real Fourier analysis on the binary groups of A1

All sums in this file use counting measure. The factor in the analysis
map makes synthesis its two-sided inverse.
-/

open Finset
noncomputable section
namespace BL.A1.Walsh

abbrev Bits (r : ℕ) := Fin r → ZMod 2

variable {r : ℕ}

def χ (a x : Bits r) : ℝ := if a ⬝ᵥ x = 0 then 1 else -1

@[simp] theorem zero_left (x : Bits r) : χ 0 x = 1 := by simp [χ]
@[simp] theorem zero_right (a : Bits r) : χ a 0 = 1 := by simp [χ]
theorem comm (a x : Bits r) : χ a x = χ x a := by rw [χ, dotProduct_comm, χ]

private theorem sign_mul (x y : ZMod 2) :
    (if x+y = 0 then (1:ℝ) else -1) =
    (if x = 0 then (1:ℝ) else -1) * (if y = 0 then (1:ℝ) else -1) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;> simp [CharTwo.add_self_eq_zero]

theorem add_left (a b x : Bits r) : χ (a+b) x = χ a x * χ b x := by
  simp only [χ, add_dotProduct, sign_mul]

theorem add_right (a x y : Bits r) : χ a (x+y) = χ a x * χ a y := by
  simp only [χ, dotProduct_add, sign_mul]

theorem self_add (a : Bits r) : a+a = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (a i)

theorem sum_zero {a : Bits r} (ha : a ≠ 0) : ∑ x, χ a x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp ha
  have he : χ a (Pi.single i 1) = -1 := by simp [χ, hi]
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Bits r)) (χ a)
  simp only [Equiv.coe_addRight, add_right, he, mul_neg_one, sum_neg_distrib] at h
  linarith

theorem orth (a b : Bits r) :
    ∑ x, χ a x * χ b x = if a = b then (Fintype.card (Bits r) : ℝ) else 0 := by
  simp_rw [← add_left]
  by_cases h : a = b
  · subst b
    simp [self_add]
  · have hn : a+b ≠ 0 := fun he => h (add_right_cancel (he.trans (self_add b).symm))
    rw [sum_zero hn, if_neg h]

/-- Unnormalized synthesis and normalized analysis. -/
def synth (f : Bits r → ℝ) (x : Bits r) : ℝ := ∑ a, f a * χ a x

def coeff (f : Bits r → ℝ) (x : Bits r) : ℝ := synth f x / Fintype.card (Bits r)

theorem synth_synth (f : Bits r → ℝ) (x : Bits r) :
    synth (synth f) x = f x * Fintype.card (Bits r) := by
  unfold synth
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ a, f a * ∑ y, χ a y * χ x y := by
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [comm x y, mul_assoc]
    _ = _ := by simp [orth, mul_ite]

theorem synth_coeff (f : Bits r → ℝ) : synth (coeff f) = f := by
  funext x
  have hc : (Fintype.card (Bits r) : ℝ) ≠ 0 := by positivity
  calc
    _ = synth (synth f) x / Fintype.card (Bits r) := by
      change ∑ a, synth f a / (Fintype.card (Bits r) : ℝ) * χ a x =
        (∑ a, synth f a * χ a x) / Fintype.card (Bits r)
      rw [sum_div]
      exact sum_congr rfl fun a _ => div_mul_eq_mul_div _ _ _
    _ = _ := by rw [synth_synth, mul_div_cancel_right₀ _ hc]

theorem coeff_synth (f : Bits r → ℝ) : coeff (synth f) = f := by
  funext x
  rw [coeff, synth_synth, mul_div_cancel_right₀ _ (by positivity)]

theorem parseval (f : Bits r → ℝ) :
    ∑ x, synth f x ^ 2 = Fintype.card (Bits r) * ∑ a, f a ^ 2 := by
  calc
    _ = ∑ a, f a * synth (synth f) a := by
      simp only [sq]
      conv_lhs => arg 2; ext x; lhs; unfold synth
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      change _ = f a * ∑ x, synth f x * χ x a
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [comm a x]; ring
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [synth_synth]; ring

end BL.A1.Walsh

