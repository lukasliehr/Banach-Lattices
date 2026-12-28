import Mathlib

/-! # The patterns and the scalar tests used for the AM-space in Q5 -/

open Filter Topology
noncomputable section

namespace BL.Q5

abbrev Branch := ℕ → Bool
abbrev V := Fin 2 → ℝ
abbrev S := Fin 5

/-- Almost disjoint supports. Each of the five colors recurs infinitely often. -/
structure System where
  B : Branch → Set ℕ
  s : Branch → ℕ → S
  inter : ∀ ξ η, ξ ≠ η → (B ξ ∩ B η).Finite
  recur : ∀ ξ i, {n | n ∈ B ξ ∧ s ξ n = i}.Infinite

theorem System.infinite (P : System) (ξ : Branch) : (P.B ξ).Infinite :=
  (P.recur ξ 0).mono (fun _ h => h.1)

def System.gen (P : System) (v : S → V) (ξ : Branch) (n : ℕ) : V :=
  (P.B ξ).indicator (fun k => v (P.s ξ k)) n

theorem System.gen_of_mem (P : System) (v : S → V) (ξ : Branch) {n : ℕ} (h : n ∈ P.B ξ) :
    P.gen v ξ n = v (P.s ξ n) := Set.indicator_of_mem h _

theorem System.gen_of_notMem (P : System) (v : S → V) (ξ : Branch) {n : ℕ} (h : n ∉ P.B ξ) :
    P.gen v ξ n = 0 := Set.indicator_of_notMem h _

def pairing (a x : ℕ → V) : ℝ := ∑' l, a l ⬝ᵥ x l

/-- Five increasing sequences share all other limits. The five limits
on the selected generator differ by a nonzero linear functional applied
to the five directions. -/
def Selects (P : System) (v : S → V) : Prop :=
  ∀ (a : ℕ → ℕ → V) (β : ℕ → Branch → ℝ) (M δ : ℝ),
    (∀ n, Summable fun l => ‖a n l‖) → (∀ n, ∑' l, ‖a n l‖ ≤ M) →
    (∀ n ξ, |β n ξ| ≤ M) → (∀ n, (Function.support (β n)).Countable) →
    0 < δ → (∀ n, δ ≤ |a n n 0|) →
    ∃ (ξ : Branch) (r : S → ℕ → ℕ) (z : V) (c : ℝ),
      z ≠ 0 ∧ (∀ i, StrictMono (r i)) ∧
      (∀ x : ℕ → V, Tendsto x atTop (𝓝 0) →
        ∃ b : ℝ, ∀ i, Tendsto (fun n => pairing (a (r i n)) x) atTop (𝓝 b)) ∧
      (∀ η, η ≠ ξ → ∃ b : ℝ, ∀ i,
        Tendsto (fun n => pairing (a (r i n)) (P.gen v η) + β (r i n) η) atTop (𝓝 b)) ∧
      ∀ i, Tendsto (fun n => pairing (a (r i n)) (P.gen v ξ) + β (r i n) ξ)
        atTop (𝓝 (c + z ⬝ᵥ v i))

end BL.Q5
