import Lean_Code.Core.Order

/-! # The optimal weak Fatou constant and greatest Fatou minorant -/

open Filter Topology Set
namespace BL.Targets

def ab : Prop :=
  ∀ L : ℝ, 1 < L →
    let X := Set.Icc (0 : ℝ) 1
    let E := C(X, ℝ)
    let LatticeNorm := fun r : E → ℝ =>
      (∀ f, 0 ≤ r f) ∧ (∀ f g, r (f + g) ≤ r f + r g) ∧
      (∀ (a : ℝ) f, r (a • f) = |a| * r f) ∧
      (∀ f g, |f| ≤ |g| → r f ≤ r g) ∧ (∀ f, r f = 0 → f = 0)
    let Weak := fun (positive : Prop) (r : E → ℝ) (K : ℝ) =>
      1 ≤ K ∧ ∀ (A : Set E) (f : E), A.Nonempty → DirectedOn (· ≤ ·) A →
        (positive → ∀ g ∈ A, 0 ≤ g) → IsLUB A f →
        ∀ M : ℝ, (∀ g ∈ A, r g ≤ M) → r f ≤ K * M
    let Seq := fun (r : E → ℝ) (K : ℝ) =>
      1 ≤ K ∧ ∀ (u : ℕ → E) (f : E), Monotone u → (∀ i, 0 ≤ u i) →
        IsLUB (Set.range u) f → ∀ M : ℝ, (∀ i, r (u i) ≤ M) → r f ≤ K * M
    let Complete := fun r : E → ℝ =>
      ∀ u : ℕ → E, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, r (u i - u j) < ε) →
        ∃ f : E, Tendsto (fun i => r (u i - f)) atTop (𝓝 0)
    let I := fun n : ℕ => {x : X | (1/2 : ℝ)^n < x.val ∧ x.val < 2*(1/2 : ℝ)^n}
    let q := fun f : E => sSup (Set.range (fun n : {j : ℕ // 1 ≤ j} =>
      (L⁻¹)^n.val * sSup ((fun x => |f x|) '' I n.val)))
    ∃ p : E → ℝ, LatticeNorm p ∧ ¬Complete p ∧
      IsLeast {K : ℝ | Weak True p K} L ∧ IsLeast {K : ℝ | Weak False p K} L ∧
      IsLeast {K : ℝ | Seq p K} L ∧
      IsGreatest {r : E → ℝ | LatticeNorm r ∧ Weak True r 1 ∧ r ≤ p} q ∧
      IsGreatest {r : E → ℝ | LatticeNorm r ∧ Seq r 1 ∧ r ≤ p} q ∧
      (¬ ∃ (r : E → ℝ) (a b : ℝ), LatticeNorm r ∧ Seq r 1 ∧
        0 < a ∧ 0 < b ∧ ∀ f, a * p f ≤ r f ∧ r f ≤ b * p f) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : E, 0 ≤ f ∧ f ≤ 1 ∧
        (∀ x ∉ I n, f x = 0) ∧ p f = 1 ∧ q f = (L⁻¹)^n

end BL.Targets
