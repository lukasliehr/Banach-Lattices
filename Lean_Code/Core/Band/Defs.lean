import Lean_Code.Core.Order

/-!
# Order completeness, disjointness, bands and atoms

Completeness is expressed with least upper bounds and does not require
giving a meaning to the supremum of an unbounded set. Band projections
are expressed as bounded linear idempotents between zero and the identity.
-/

namespace BL

/-- Order completeness for nonempty sets bounded above. -/
def IsDedekindComplete (X : Type*) [PartialOrder X] : Prop :=
  ∀ s : Set X, s.Nonempty → BddAbove s → ∃ z, IsLUB s z

section Order
variable {X : Type*} [NormedAddCommGroup X] [Lattice X]

/-- Lattice disjointness of two vectors of arbitrary signs. -/
def DisjointVec (x y : X) : Prop := |x| ⊓ |y| = 0

variable [NormedSpace ℝ X]

/-- Every positive vector below a positive atom is on its ray. -/
def IsLatticeAtom (x : X) : Prop :=
  0 < x ∧ ∀ z, 0 ≤ z → z ≤ x → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t • x

/-- Solidity of a linear subspace. -/
def IsLatticeIdeal (S : Submodule ℝ X) : Prop :=
  ∀ ⦃x y : X⦄, y ∈ S → |x| ≤ |y| → x ∈ S

/-- A band is an ideal closed under existing positive suprema. -/
structure IsBand (S : Submodule ℝ X) : Prop where
  ideal : IsLatticeIdeal S
  closed : ∀ (s : Set X), s.Nonempty → s ⊆ S → (∀ x ∈ s, 0 ≤ x) →
    ∀ z : X, IsLUB s z → z ∈ S

/-- A bounded projection dominated on positive vectors by the identity. -/
structure IsBandProjection (P : X →L[ℝ] X) : Prop where
  pos : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ P x
  le : ∀ ⦃x : X⦄, 0 ≤ x → P x ≤ x
  idem : ∀ x, P (P x) = P x

end Order

end BL
