import Lean_Code.Dyadic.Reflexive.Defs
import Lean_Code.Dyadic.Partition.Cut

/-! # Function lattices and the complemented disjoint span problem -/

open MeasureTheory
namespace BL.Q8

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

/-- A function lattice on the unit interval, realized as an ideal in L¹.
The map records the given normed lattice structure, with its own norm on
the ideal. It contains every bounded measurable function class by solidity. -/
def FunctionLattice : Prop :=
  ∃ V : X →L[ℝ] RealLp 1, Function.Injective V ∧ (∀ x, V |x| = |V x|) ∧
    IsLatticeIdeal V.range ∧ oneLp 1 ∈ V.range

/-- A continuous linear map that fixes each vector fixes its closed span.
Thus the last two hypotheses say precisely that P projects onto that span. -/
def NoDisjointSpan : Prop :=
  ∀ x : ℕ → X, (∀ i, x i ≠ 0) → Pairwise (fun i j => DisjointVec (x i) (x j)) →
    ∀ P : X →L[ℝ] X, (∀ i, P (x i) = x i) →
      (∀ z, P z ∈ (Submodule.span ℝ (Set.range x)).topologicalClosure) → False

end BL.Q8
