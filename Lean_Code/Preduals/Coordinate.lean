import Lean_Code.Preduals.Coordinate.Completion
import Lean_Code.Preduals.Coordinate.Stages
import Lean_Code.Preduals.Coordinate.State

/-! # The single-coordinate AL-space and its predual -/

noncomputable section

namespace BL.A3
open Grid

/-- The nonseparable-coordinate construction uses a pointwise ordered dual
of the union of tables, isometric to the dual of its completion. -/
def coordinate : Coordinate where
  E := Grid.E
  F := Grid.F
  toDual := Grid.duality
  H := Test
  test h := incl h.val
  unit := ⟨one, one_nonneg, le_rfl⟩
  test_norm h := (incl.norm_map h.val).trans_le (Grid.test_norm h)
  order := Grid.order_test
  norm x := (duality_apply _ _).trans (norm_abs_one x)
  lub := Grid.lub
  symbol := Grid.symbol
  symbol_sep x hx i ε hε := by
    simp only [duality_apply]
    exact Grid.symbol_sep hx i ε hε
  state := Grid.state
  state_pos := Grid.state_pos
  state_norm := Grid.state_norm
  batch := Grid.batch
  batch_state k s := (duality_apply _ _).trans (Grid.batch_state k s)
  batch_zero x hx k s hm := (duality_apply _ _).trans (Grid.batch_missing hx k s hm)

end BL.A3
