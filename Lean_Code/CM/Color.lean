import Lean_Code.CM.Color.Selection
import Lean_Code.CM.Color.Balanced

/-! # Simultaneous exclusions and small restriction norms -/
open Filter Topology Set
namespace BL.CM

theorem colored {Q T : Type} (q : Q → Ultrafilter ℕ)
    (code : Q ↪ (ℕ → ℕ))
    (p : Ultrafilter ℕ)
    (hne : ∀ a, q a ≠ p)
    (D : ℕ → Set ℕ)
    (hD : ∀ n : ℕ, ∃! i, n ∈ D i)
    (s : T → Finset (Set ℕ))
    (ρ : T → Set Q → ℝ)
    (M : ℝ)
    (_hM : 0 ≤ M)
    (h0 : ∀ t, ρ t ∅ = 0)
    (hn : ∀ t A, 0 ≤ ρ t A)
    (hb : ∀ t A, ρ t A ≤ M)
    (ha : ∀ t A B, Disjoint A B → ρ t (A ∪ B) = ρ t A + ρ t B)
    (hex : ∀ (t : ℕ → T) (A : ℕ → Set Q), Pairwise (fun i j => Disjoint (s (t i)) (s (t j))) →
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      Tendsto (fun n => ρ (t n) (A n)) atTop (𝓝 0))
    (legal : (Q → Set ℕ) → Set ℕ → ℕ → T → Prop)
    (hl : ∀ B W, (∀ a, B a ∉ q a) → W ∈ p → ∀ (F : Finset (Set ℕ)) (h : ℕ),
      ∃ i ≥ h, ∃ t, Disjoint (s t) F ∧ legal B W i t)
    (η : ℝ) (hη : 0 < η) :
    ∃ (B : Q → Set ℕ) (W : Set ℕ) (R G : ℕ → Set Q),
      (∀ a, B a ∉ q a) ∧ W ∈ p ∧ (∀ a, ∀ᶠ n in atTop, a ∉ R n) ∧
      (∀ i a, a ∉ G i → D i ∩ W ⊆ B a) ∧
      ∀ (n : ℕ) (F : Finset (Set ℕ)) (h : ℕ), ∃ i ≥ h, ∃ t,
        Disjoint (s t) F ∧ legal B W i t ∧ ρ t (G i \ R n) < η := by
  let r (t : T) : Color.Charge Q := ⟨ρ t, h0 t, hn t, ha t⟩
  let valid (B : Q → Set ℕ) (W : Set ℕ) (G : ℕ → Set Q) :=
    (∀ a, B a ∉ q a) ∧ W ∈ p ∧ ∀ i a, a ∉ G i → D i ∩ W ⊆ B a
  have hh (ν : Color.Charge Q) {ε : ℝ} (he : 0 < ε) :
      ∃ B W G, valid B W G ∧ ∀ᶠ i in atTop, ν.measure (G i) < ε := by
    obtain ⟨B,W,G,h1,h2,h3,h4⟩ :=
      Color.colors q code p hne D hD ν.measure ν.measure_continuous he
    exact ⟨B,W,G,⟨h1,h2,h3⟩,h4⟩
  obtain ⟨B,W,R,G,⟨h1,h2,h3⟩,h4,h5⟩ := Color.select s r (fun t => hb t univ)
    hex valid hh legal (fun B W _ h => hl B W h.1 h.2.1) hη
  exact ⟨B,W,R,G,h1,h2,h4,h3,h5⟩

end BL.CM
