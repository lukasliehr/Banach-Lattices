import Lean_Code.Preduals.Selection.Defs

/-! # The common transport estimate for projections and weak-star closures -/

namespace BL.A3.Selection
variable {D : Coordinate} {K : Type} {c : Coloring D K}

def Allowed (c : Coloring D K) (s : Finset K) (h : D.H) (M a b : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g, c i j = some g → M ≤ b ∨ (g = h ∧ a ≤ b)

def Estimates (Z : Family c) (R : K → K → Prop) (C : ℝ) : Prop :=
  ∀ (e : Bool) (h : D.H) (M a b : ℝ), 0 ≤ M → 0 ≤ a →
    ∀ (s : Finset K), (s : Set K).Pairwise R → Allowed c s h M a b →
    ∀ x : K → Arrays c, (∀ i ∈ s, x i ∈ Z i e h M a) →
    ∀ u : K → ℝ, (∀ i, |u i| ≤ 1) →
    ‖∑ i ∈ s, u i • x i‖ ^ 8 ≤ C^8 * ((s.card : ℝ)^2 * b^8 + s.card * M^8)

end BL.A3.Selection
