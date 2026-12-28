import Mathlib

/-! # Binary groups and labels for the approximation example -/

namespace BL.A1

/-- Number of separating forms at level n. -/
def d (n : ℕ) : ℕ := 2 ^ (10+n)

abbrev G (n : ℕ) := Fin (d n / 2) → ZMod 2
abbrev H (n : ℕ) := Fin (d n / 16) → ZMod 2
abbrev Label (n : ℕ) := Fin (d (n+1)) × Bool

theorem d_succ (n : ℕ) : d (n+1) = 2 * d n := by
  rw [d, d, ← Nat.add_assoc, pow_succ, Nat.mul_comm]

/-- At level n the labels use the signs of the forms at level n+1.
The duality between binary groups and their forms is the dot product. -/
structure Codes (n : ℕ) where
  b : Fin (d n) → G n
  b_ne : ∀ i, b i ≠ 0
  separation : ∀ x y : G n, x ≠ y →
    d n / 16 ≤ (Finset.univ.filter (fun i => b i ⬝ᵥ x ≠ b i ⬝ᵥ y)).card
  length : G n → ℕ
  length_zero : length 0 = 0
  length_add : ∀ x y, length (x + y) ≤ length x + length y
  length_b : ∀ i, length (b i) ≤ 1
  π : Label n → G n →ₗ[ZMod 2] H n
  dual : Label n → H n →ₗ[ZMod 2] G n
  adjoint : ∀ t η x, dual t η ⬝ᵥ x = η ⬝ᵥ π t x
  onto : ∀ t, Function.Surjective (π t)
  pair : ∀ t u, t ≠ u → Function.Surjective fun x => (π t x, π u x)
  high : ∀ t η, η ≠ 0 → 2 * (d n / 128) < length (dual t η)

end BL.A1
