import Lean_Code.Preduals.Array.Estimates
import Lean_Code.Preduals.Coloring

/-! # The finite tests resulting from failure at every coordinate -/

open Set Cardinal
open scoped Classical

namespace BL.A3.Selection

variable {D : Coordinate} {K : Type} {c : Coloring D K}

abbrev Family (c : Coloring D K) := K → Bool → D.H → ℝ → ℝ → Set (Arrays c)

def Good (Z : Family c) (C : ℝ) (i : K) : Prop :=
  ∀ (e : Bool) (h : D.H) (M a : ℝ), 0 ≤ M → 0 ≤ a →
    ∀ x ∈ Z i e h M a, (∀ j, i ≠ j → x.val j = 0) ∧ D.p h (x.val i) ≤ C * a

/-- All witnesses reach the same target with the same nonzero value. -/
def Fixed (Z : Family c) (R : K → K → Prop) (e : Bool) (h : D.H) (M a : ℝ) : Prop :=
  ∃ (v : D.E) (j : K), v ≠ 0 ∧ ∀ n : ℕ, ∃ (s : Finset K) (x : K → Arrays c),
    s.card = n ∧ (s : Set K).Pairwise R ∧
    ∀ i ∈ s, x i ∈ Z i e h M a ∧ (x i).val j = v

/-- Distinct targets lie in a unit clique and sources in a star clique. -/
def Moving (Z : Family c) (R : K → K → Prop) (e : Bool) (h : D.H) (M a : ℝ) : Prop :=
  ∃ v : D.E, v ≠ 0 ∧ ∀ n : ℕ, ∃ (s : Finset K) (x : K → Arrays c) (t : K → K),
    s.card = n ∧ (s : Set K).Pairwise R ∧ Set.InjOn t (s : Set K) ∧
    Clique c none s ∧ Clique c (some D.unit) (s.image t) ∧
    ∀ i ∈ s, x i ∈ Z i e h M a ∧ (x i).val (t i) = v

/-- Single-coordinate witnesses violate the seminorm bound on a clique. -/
def Diagonal (Z : Family c) (R : K → K → Prop) (C : ℝ) (e : Bool) (h : D.H)
    (M a : ℝ) : Prop :=
  ∃ v : D.E, C * a < D.p h v ∧ ∀ n : ℕ, ∃ (s : Finset K) (x : K → Arrays c),
    s.card = n ∧ (s : Set K).Pairwise R ∧ Clique c (some h) s ∧
    ∀ i ∈ s, x i ∈ Z i e h M a ∧ (x i).val i = v ∧
      ∀ j, i ≠ j → (x i).val j = 0

def Failure (Z : Family c) (R : K → K → Prop) (C : ℝ) : Prop :=
  ∃ (e : Bool) (h : D.H) (M a : ℝ), 0 ≤ M ∧ 0 ≤ a ∧
    (Fixed Z R e h M a ∨ Moving Z R e h M a ∨ Diagonal Z R C e h M a)

end BL.A3.Selection
