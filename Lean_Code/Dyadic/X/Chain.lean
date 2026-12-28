import Lean_Code.Dyadic.X.Bounds
import Lean_Code.Dyadic.Windows

/-! # The chain bound for the first lattice -/

open Finset
namespace BL.Q8.First
open Stage

theorem chain : design.Chain := by
  refine chain_of_windows 24 (fun x _ c => mass c x.val)
    (fun x _ _ h => upper x h) ?_ (by norm_num) (fun _ _ h => b_active h)
  intro x k t
  refine le_trans (mul_le_mul_of_nonneg_left (mass_chain x.val t (stop k)) (sq_nonneg _)) ?_
  linarith only [end_energy x k]

end BL.Q8.First
