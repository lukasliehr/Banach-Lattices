import Lean_Code.Dyadic.Images

/-! # Test sequences for the local operator obstruction -/

open Filter Topology Finset
noncomputable section
namespace BL.Q3
open BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every finite restriction of the coordinate vector can be approximated
by a long average. The bound is common to all indices and restrictions. -/
structure TestSeq (P : Profile X) (x : ℕ → X) : Prop where
  bounded : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C
  null : CoordNull P x
  average : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in atTop, ∀ s : Finset Cell, ∃ (r : ℕ) (v : Vec), k ≤ r ∧
      Average v r C ∧ gauge (W s (P.b (x i)) - v) ≤ ε

/-- Operators that send all test sequences to norm-null sequences. -/
def K (P : Profile X) (T : X →L[ℝ] X) : Prop :=
  ∀ x : ℕ → X, TestSeq P x → Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 0)

/-- Every operator preserves vanishing of the coordinates on bounded
sequences. This will follow from the L¹ interpretation of the norm. -/
def StableNull (P : Profile X) : Prop :=
  ∀ (T : X →L[ℝ] X) (x : ℕ → X), (∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) →
    CoordNull P x → CoordNull P (T ∘ x)

end BL.Q3
end
