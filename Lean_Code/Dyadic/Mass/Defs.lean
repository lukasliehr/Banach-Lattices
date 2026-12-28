import Lean_Code.Dyadic.Partition.Cut

/-! # Normalized cell masses for the first dyadic lattice -/

open MeasureTheory
noncomputable section

namespace BL.Q8

def mass (c : Cell) (x : RealLp 1) : ℝ :=
  ‖cut (region_measurable c) x‖ / Real.sqrt (mesh c.1)

def energy (x : RealLp 1) (n : ℕ) : ℝ :=
  ∑ i : Node n, mass ⟨n,i⟩ x ^ 2

theorem mass_nonneg (c : Cell) (x : RealLp 1) : 0 ≤ mass c x :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem energy_nonneg (x : RealLp 1) (n : ℕ) : 0 ≤ energy x n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end BL.Q8
