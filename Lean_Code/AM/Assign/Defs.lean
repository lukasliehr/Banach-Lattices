import Lean_Code.AM.Blocks.Defs

/-! # The row tests for the Q1 patterns -/

namespace BL.Q1

/-- Some label avoids any prescribed countable set, has a small active pair
on the diagonal, and sees little mass on all other rows of the same pattern. -/
def Assigned {N : ℕ} (P : Patterns N) : Prop :=
  ∀ (m : ℕ → ℕ → I N → ℝ) (C : ℝ), 0 < C →
    (∀ n l i, 0 ≤ m n l i) →
    (∀ (n : ℕ) (s : Finset ℕ), ∑ l ∈ s, ∑ i, m n l i ≤ C) →
    ∀ D : Set BL.Q5.Branch, D.Countable →
    ∃ ξ, ξ ∉ D ∧
      (∀ n ∈ P.B ξ, m n n (some (P.k ξ n, 0)) + m n n (some (P.k ξ n, 1)) ≤ C / N) ∧
      (∀ n ∈ P.B ξ, ∀ s : Finset ℕ, (∀ l ∈ s, l ∈ P.B ξ ∧ l ≠ n) →
        ∑ l ∈ s, ∑ i, m n l i ≤ C / N)

namespace Assign

structure Data (N : ℕ) where
  m : ℕ → ℕ → I N → ℝ
  C : ℝ
  pos : 0 < C
  nonneg : ∀ n l i, 0 ≤ m n l i
  bound : ∀ (n : ℕ) (s : Finset ℕ), ∑ l ∈ s, ∑ i, m n l i ≤ C

instance (N : ℕ) : Nonempty (Data N) :=
  ⟨⟨fun _ _ _ => 0, 1, zero_lt_one, by simp, by simp⟩⟩

end Assign
end BL.Q1
