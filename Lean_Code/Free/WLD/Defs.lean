import Lean_Code.Free.WCG

/-! # Countable supports for weakly Lindelöf determined spaces -/

namespace BL.F8

/-- A bounded linearly dense set which countably supports every functional. -/
def Witness {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (D : Set X) : Prop :=
  Bornology.IsBounded D ∧ Dense ((Submodule.span ℝ D) : Set X) ∧
    ∀ f : X →L[ℝ] ℝ, {x : X | x ∈ D ∧ f x ≠ 0}.Countable

/-- Weak Lindelöf determination in its formulation by countable supports. -/
def WLD (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ D : Set X, Witness D

end BL.F8
