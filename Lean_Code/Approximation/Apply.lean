import Lean_Code.Approximation.Apply.Witness
import Lean_Code.Approximation.Growth

/-!
# The positive approximation obstruction and negative trace on the same lattice

All estimates are specialized to the product space and binary rectangles.
The MAP provides compact diagonal vanishing and independence of nuclear trace.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BL.A1.Apply

variable (D : Weighted μ RectIndex) (C : ∀ n, Codes n)
    (hB : ∀ n j, D.B ⟨n,j⟩ = B C n j)
    (hw : ∀ n j, D.w ⟨n,j⟩ = Real.sqrt (d (n+1)))

/-- The actual series of positive rectangle terms minus the initial diagonal. -/
def operator : D.X →L[ℝ] D.X := (levels D C hB hw).expansion.op

include hB hw in
theorem rectangle_series :
    Summable (fun r : RectIndex =>
      ‖(rectForm D C r.1 r.2).smulRight (rectVec D C r.1 r.2)‖) :=
  (levels D C hB hw).rectangles.summable_norm

include hB hw in
theorem obstruction (hmap : HasMetricApproximationProperty D.X) : CompactObstruction D.X := by
  obtain ⟨hk, hp, htest⟩ := test D C hB hw hmap
  exact ⟨testSet D C, hk, hp, gap, gap_pos, htest⟩

include hB hw in
theorem negative_trace (hmap : HasMetricApproximationProperty D.X) :
    Monotone (operator D C hB hw) ∧ A2.nuclear (operator D C hB hw) ∧ A2.HasTrace (operator D C hB hw) (-1) := by
  obtain ⟨hp, ht⟩ := A2.expansion_of_levels (levels D C hB hw)
    (compact_diagonal D C hB hw hmap) (positive_drop D C hB hw) hmap
  exact ⟨hp, ht.1, ht⟩

include hB hw in
theorem conclusions (hmap : HasMetricApproximationProperty D.X) :
    CompactObstruction D.X ∧ ¬HasPositiveApproximationProperty D.X ∧
      ∃ U : D.X →L[ℝ] D.X, Monotone U ∧ A2.nuclear U ∧ A2.HasTrace U (-1) := by
  have ht := obstruction D C hB hw hmap
  exact ⟨ht, ht.not_pap, operator D C hB hw, negative_trace D C hB hw hmap⟩

/-- In the canonical model all the weight and incidence hypotheses are discharged. -/
theorem model_conclusions (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n)
    (hmap : HasMetricApproximationProperty (model p hp C).X) :
    CompactObstruction (model p hp C).X ∧
    ¬HasPositiveApproximationProperty (model p hp C).X ∧
    ∃ U : (model p hp C).X →L[ℝ] (model p hp C).X,
      Monotone U ∧ A2.nuclear U ∧ A2.HasTrace U (-1) :=
  conclusions (model p hp C) C (model_B p hp C) (model_w p hp C) hmap

end BL.A1.Apply
