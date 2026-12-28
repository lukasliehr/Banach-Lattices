import Mathlib

/-! # Successive averages and their consecutive differences -/

noncomputable section
namespace BL.Q6

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : ℕ → X →L[ℝ] X) (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)

/-- Dyadic averages on one finite block of levels. -/
def avg (j : ℕ) : X →L[ℝ] X := ∑ i ∈ s j, c j i • E i

/-- The first operator is the first average. -/
def diff : ℕ → X →L[ℝ] X
  | 0 => avg E c s 0
  | j+1 => avg E c s (j+1) - avg E c s j

theorem diff_zero : diff E c s 0 = avg E c s 0 := rfl
theorem diff_succ (j : ℕ) :
    diff E c s (j+1) = avg E c s (j+1) - avg E c s j := rfl

end BL.Q6
end
