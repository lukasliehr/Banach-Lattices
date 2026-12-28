import Lean_Code.Approximation.Growth.Weights
import Lean_Code.Approximation.Weighted.Defs
import Lean_Code.Approximation.Product.Partition

/-! # The weighted realization from a bound on the rectangle masses -/

namespace BL.A1
open MeasureTheory
noncomputable section

/-- Assemble the weighted lattice data using only the one-sided estimate
on the probability of each right half. -/
def modelOf (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n)
    (hB : ∀ n j, μ.real (B C n j) ≤ 1 / (Fintype.card (H n) : ℝ)) :
    Weighted μ RectIndex where
  p := p
  hp := hp
  B i := B C i.1 i.2
  meas i := measurableSet_B C i.1 i.2
  w i := Real.sqrt (d (i.1+1))
  pos i := Real.sqrt_pos.mpr (d_real_pos (i.1+1))
  summable := summable_weights p hp C hB

end
end BL.A1
