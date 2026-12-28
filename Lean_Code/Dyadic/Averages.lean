import Lean_Code.Dyadic.Averages.Early
import Lean_Code.Dyadic.Averages.Tails

/-! # Uniform signed bounds from the stagewise dyadic transform estimate -/

namespace BL.Q6

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem uniform (E : ℕ → X →L[ℝ] X) (C : ℝ)
    (hb : ∀ (s : Finset ℕ) (d : ℕ → ℝ), (∀ k, |∑ m ∈ s with k ≤ m, d m| ≤ 1) →
      (∑ m ∈ s, d m ^ 2 ≤ 8) → ∀ x : X, ‖∑ m ∈ s, d m • E m x‖ ≤ C * ‖x‖) :
    ∀ t : Finset ℕ, ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → ∀ x : X,
      ‖∑ j ∈ t, e j • diff E coeff block j x‖ ≤ C * ‖x‖ := by
  intro t e he x
  obtain ⟨s,d,ht,hd,h⟩ := tails E t e he
  have heq := DFunLike.congr_fun h x
  simp only [_root_.sum_apply,smul_apply] at heq
  rw [heq]
  exact hb s d ht hd x

end BL.Q6
