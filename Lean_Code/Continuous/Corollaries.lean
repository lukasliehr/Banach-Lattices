import Lean_Code.Continuous.Main
import Lean_Code.Continuous.Ideal
import Lean_Code.Continuous.Exhaust.Approximation
import Lean_Code.Approximation.Compact

/-! # Q7 for Banach ideals of measurable functions and for sequence ideals -/

open MeasureTheory
namespace BL.Q7

local notation "CI" => C(Set.Icc (0 : ℝ) 1, ℝ)

theorem example_map :
    TopologicalSpace.SeparableSpace CI ∧ HasMetricApproximationProperty CI := interval_map

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

theorem functionIdeal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : Y ↪o (α →ₘ[μ] ℝ))
    (hsolid : ∀ (y : Y) (f : α →ₘ[μ] ℝ), |f| ≤ |e y| → ∃ x, e x = f) :
    ¬ IsComplementedIn CI Y :=
  main (sigmaComplete_functionIdeal e hsolid)

theorem sequenceIdeal {ι : Type*} (e : Y ↪o (ι → ℝ))
    (hsolid : ∀ (y : Y) (f : ι → ℝ), |f| ≤ |e y| → ∃ x, e x = f) :
    ¬ IsComplementedIn CI Y :=
  main (sigmaComplete_sequenceIdeal e hsolid)

end BL.Q7

