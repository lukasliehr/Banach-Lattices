import Lean_Code.RK.Remainder
import Lean_Code.RK.Decompose
import Lean_Code.RK.Bridge

/-! # A regular operator lattice where the Riesz–Kantorovich formula fails

The same ordered pair of Banach lattices witnesses every conclusion. The
schedule is fixed before the positive operator or the two input maps are
chosen. An individual operator determines a matrix, three diagonal constants
and hence a positive column map and a positive residual.
-/

open Filter Topology
namespace BL.RK

theorem main : BL.Targets.rk := by
  obtain ⟨S⟩ := system_exists Mixed.request
  apply S.statement
  intro T hp
  obtain ⟨M,h⟩ := S.E.matrix S.F T hp
  obtain ⟨c,hc₀,hc⟩ := System.constants h
  have hr := System.relation h hc
  have hl := System.lower_centers h hc
  obtain ⟨B,hB,ht⟩ := Mat.remainder hc hr hl
  obtain ⟨g,D,hg,hD,hu,hs⟩ := System.decompose h (c 1) (c 2) B hB
    (fun p => ht (Strip.initial p) (System.offRoot h p))
    (fun i r hr' => ht (r.strip (S.lab i)) (System.offSlot h i r hr'))
  exact ⟨c 1,c 2,g,D,hc₀ 1,hc₀ 2,hg,hD,hu,hs⟩

end BL.RK
