import Lean_Code.Dyadic.Weak
import Lean_Code.Dyadic.X.Thin
import Lean_Code.Dyadic.Cuts

/-! # The operator estimates for the first function lattice -/

namespace BL.Q8.First
open Q3 Stage

theorem weak_test : WeakTest design.profile := by
  refine Q3.weak square regular height M m depth height_pos height_tendsto
    M_pos m_ge m_bound tail_at ?_
  intro A hA hs
  refine thin A hA fun k i => ?_
  have he := hs k i
  rw [show μI.real (region ⟨depth k,i⟩) = mesh (depth k) from region_mass _] at he
  exact he

theorem comm (i : Cell) (T : X →L[ℝ] X) :
    K design.profile ((design.restrict (region_measurable i)).comp T -
      T.comp (design.restrict (region_measurable i))) :=
  cell_commutator regular local_design chain i T

end BL.Q8.First
