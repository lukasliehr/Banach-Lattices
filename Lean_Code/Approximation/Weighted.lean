import Lean_Code.Approximation.Weighted.Convex
import Lean_Code.Approximation.Weighted.Cylinders

/-! # The uniformly convex weighted function lattice for A1 -/

open MeasureTheory TopologicalSpace

namespace BL.A1.Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable (D : Weighted μ I)

/-- Combined norm with the weight and the restricted L² norm separated. -/
theorem norm_formula_powers (x : D.X) :
    ‖x‖ ^ D.p = ‖D.ι x‖ ^ D.p +
      ∑' i, D.w i ^ D.p * ‖cut μ (D.meas i) (D.ι x)‖ ^ D.p := by
  rw [D.norm_formula]
  exact congrArg (_ + ·) (tsum_congr fun i => Real.mul_rpow (D.pos i).le (norm_nonneg _))

/-- The diagonal vectors for all essentially bounded measurable functions
exist uniquely, with a bound independent of the function. -/
theorem bounded_measurable [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ t ∂μ, |f t| ≤ C) :
    ∃! x : D.X, ⇑(D.ι x) =ᵐ[μ] f ∧ ‖x‖ ≤ C * D.bound := by
  have hm : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C
    (by simpa only [Real.norm_eq_abs])
  let y := hm.toLp f
  have he : ⇑y =ᵐ[μ] f := hm.coeFn_toLp
  have hy : ∀ᵐ t ∂μ, |y t| ≤ C := by
    filter_upwards [he, h] with t ht hu
    exact (congrArg abs ht).le.trans hu
  let x := D.pack y (D.tuple_mem_of_ae y hC hy)
  refine ⟨x, ⟨he, D.norm_le_of_ae x hC hy⟩, ?_⟩
  rintro z ⟨hz, _⟩
  exact D.ι_injective (Lp.ext (hz.trans he.symm))

/-- The weighted space is a closed sublattice of the stated ℓᵖ sum. -/
theorem realization [Countable I] [SeparableSpace (H μ)] :
    IsClosed (D.graph : Set D.Ambient) ∧ (∀ x ∈ D.graph, |x| ∈ D.graph) ∧
    Function.Injective D.ι ∧ SeparableSpace D.X ∧ UniformConvexSpace D.X :=
  ⟨D.graph_closed, fun _ => D.abs_mem_graph, D.ι_injective, D.separable, D.uniformConvex⟩

end BL.A1.Weighted
