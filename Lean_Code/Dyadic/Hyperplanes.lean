import Lean_Code.Dyadic.X.Operators
import Lean_Code.Dyadic.Bands
import Lean_Code.Dyadic.Codimension

/-! # Q3. The first dyadic lattice excludes every finite positive codimension -/

namespace BL.Q3
open Q8 First

/-- This conclusion applies to all isomorphisms of the underlying Banach
spaces. It uses no order preservation by the isomorphism. -/
theorem first_atomless.{v} : AllAtomless.{v} First.X := by
  intro Y _ _ _ _ _ _ _ U a
  exact atomless square regular local_design chain tail weak_test U a

theorem first_codim.{v} : NoFiniteCodim.{v} First.X :=
  finite_codim first_atomless

/-- Q3 and Q8 hold for one and the same function lattice. -/
theorem main.{v} :
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X ∧
    Q3.AllAtomless.{v} X ∧ Q3.NoFiniteCodim.{v} X := by
  obtain ⟨hl,hs,hi,hr,hd⟩ := First.properties
  exact ⟨First.X,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hl,hs,hi,hr,hd,first_atomless,first_codim⟩

end BL.Q3
