import Lean_Code.Approximation.Trace.Test
import Lean_Code.Approximation.Compact

/-! # Public statements for approximation and sublattice realizations -/

open Filter Topology MeasureTheory
namespace BL

/-- Finite-rank contractions converging in norm at every vector. -/
def HasSequentialMAP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ R : ℕ → X →L[ℝ] X, (∀ i, FiniteDimensional ℝ (LinearMap.range (R i).toLinearMap)) ∧
    (∀ i, ‖R i‖ ≤ 1) ∧ ∀ x, Tendsto (fun i => R i x) atTop (𝓝 x)

namespace A1

/-- A concrete linear isometric embedding into a countable ℓᵖ sum of real
Hilbert lattices. The last condition states closure under coordinate moduli. -/
def IsLpL2Sublattice (p : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S) (_ : IsProbabilityMeasure ν)
    (I : Type) (_ : I ≃ ℕ) (_ : Fact (1 ≤ ENNReal.ofReal p))
    (J : X →ₗᵢ[ℝ] ↥(lp (fun _ : I => Lp ℝ 2 ν) (ENNReal.ofReal p))),
    IsClosed (Set.range J) ∧ ∀ x i, J |x| i = |J x i|

end A1
end BL
