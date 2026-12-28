import Lean_Code.Approximation.Contractions
import Lean_Code.Approximation.Apply
import Lean_Code.Approximation.Weighted

/-! # A1 and A2. A uniformly convex example with the metric approximation
property, no positive compact approximation and a negative nuclear trace. -/

open Filter Topology
noncomputable section
namespace BL

namespace A1

/-- A single concrete choice for both A1 and A2, with no free parameters
besides the exponent and its strict lower bound. -/
abbrev ExampleSpace (p : ℝ) (hp : 2 < p) := (model p hp codes).X

theorem contractions (p : ℝ) (hp : 2 < p) : HasSequentialMAP (ExampleSpace p hp) :=
  Fourier.normalized_sequence (model p hp codes) codes (Weighted.dense_prefix _)
    (scale _) (one_le_scale _) (scale_tendsto _) (approx_bound p hp codes)

theorem example_map (p : ℝ) (hp : 2 < p) :
    HasMetricApproximationProperty (ExampleSpace p hp) := by
  obtain ⟨R,hf,hb,ht⟩ := contractions p hp
  exact metricApproximation_of_contractions hf hb ht

/-- All conclusions of A1, together with the A2 operator on that same space. -/
theorem joint (p : ℝ) (hp : 2 < p) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      IsLpL2Sublattice p X ∧ TopologicalSpace.SeparableSpace X ∧ UniformConvexSpace X ∧
      HasSequentialMAP X ∧ HasMetricApproximationProperty X ∧
      CompactObstruction X ∧ ¬ HasPositiveApproximationProperty X ∧
      ∃ U : X →L[ℝ] X, Monotone U ∧ A2.nuclear U ∧ A2.HasTrace U (-1) := by
  have hm := example_map p hp
  exact ⟨ExampleSpace p hp, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, realization p hp codes, inferInstance,
    inferInstance, contractions p hp, hm, Apply.model_conclusions p hp codes hm⟩

theorem main (p : ℝ) (hp : 2 < p) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      IsLpL2Sublattice p X ∧ TopologicalSpace.SeparableSpace X ∧ UniformConvexSpace X ∧
      HasSequentialMAP X ∧ HasMetricApproximationProperty X ∧
      CompactObstruction X ∧ ¬ HasPositiveApproximationProperty X := by
  obtain ⟨X, _, _, _, _, _, _, _, hi, hs, hu, hr, hm, ho, hn, _⟩ := joint p hp
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hi, hs, hu, hr, hm, ho, hn⟩

end A1

namespace A2

/-- A2 on precisely the product lattice constructed for A1. -/
theorem main (p : ℝ) (hp : 2 < p) :
    ∃ U : A1.ExampleSpace p hp →L[ℝ] A1.ExampleSpace p hp,
      Monotone U ∧ nuclear U ∧ HasTrace U (-1) :=
  (A1.Apply.model_conclusions p hp A1.codes (A1.example_map p hp)).2.2

end A2
end BL

