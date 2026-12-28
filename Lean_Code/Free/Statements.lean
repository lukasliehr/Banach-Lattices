import Lean_Code.Free.WCG

/-! # Public predicates for weak compact generation and block decompositions -/

namespace BL.F1

/-- Weak compact generation by lattice operations and norm closure. -/
def LWCG (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] : Prop :=
  ∃ K : Set X, IsCompact (toWeakSpace ℝ X '' K) ∧
    ∀ D : Submodule ℝ X, IsClosed (D : Set X) → K ⊆ D →
      (∀ z ∈ D, |z| ∈ D) → D = ⊤

/-- A concrete unconditional decomposition with copies of the separable Hilbert
space ℓ²(ℕ). The constants work simultaneously for all the blocks. -/
def HilbertBlocks (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (J : (ℕ → ℕ) → (↥(lp (fun _ : ℕ => ℝ) 2)) →L[ℝ] E) (P : (ℕ → ℕ) → E →L[ℝ] (↥(lp (fun _ : ℕ => ℝ) 2))),
    (∀ γ (v : (↥(lp (fun _ : ℕ => ℝ) 2))), ‖v‖ ≤ ‖J γ v‖ ∧ ‖J γ v‖ ≤ 3 / 2 * ‖v‖) ∧
    (∀ γ v, P γ (J γ v) = v) ∧
    (∀ γ η, γ ≠ η → ∀ v, P γ (J η v) = 0) ∧
    ∀ x : E, HasSum (fun γ => J γ (P γ x)) x

end BL.F1
