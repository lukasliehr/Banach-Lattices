import Lean_Code.Approximation.Apply.Cells
import Lean_Code.Approximation.Product.Masses

/-!
# Discharging the finite-level hypotheses for the weighted product model

All estimates here are for the constructed weighted space itself. The only
inputs are the choice of codes, the B sets defining the weights, and the
values of the weights. Compact diagonal vanishing also uses the MAP.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BL.A1.Apply

/-- Turn compact-set MAP into a net of contractions by testing finite sets.
The product order records both the finite set and the accuracy. -/
theorem net_of_map {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hmap : HasMetricApproximationProperty X) :
    ∃ R : Finset X × ℕ → X →L[ℝ] X,
      (∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap)) ∧
      (∀ j, ‖R j‖ ≤ 1) ∧ ∀ x, Tendsto (fun j => R j x) atTop (𝓝 x) := by
  classical
  choose R hR using fun j : Finset X × ℕ =>
    hmap (j.1 : Set X) (j.1.finite_toSet.isCompact) (1 / (j.2 + 1 : ℝ)) (by positivity)
  refine ⟨R, fun j => (hR j).1, fun j => (hR j).2.1, ?_⟩
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({x} : Finset X), n)] with j hj
  rw [dist_eq_norm]
  have hx : x ∈ j.1 := hj.1 (Finset.mem_singleton_self x)
  exact ((hR j).2.2 x hx).trans_le ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hj.2) (1 : ℝ))).trans hn.le)

variable (D : Weighted μ RectIndex) (C : ∀ n, Codes n)

/-- The full label mass controls relative intersections of an A side with
all the weighted B sides simultaneously. -/
theorem norm_left
    (hB : ∀ n j, D.B ⟨n,j⟩ = B C n j) (n : ℕ) (j : Rect n) :
    ‖rectVec D C n j‖ ≤ Real.sqrt (2 / count n) * D.bound := by
  apply D.norm_indic_le
  · exact (measureReal_A_le C n j).trans
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (card_H_pos n).le)
  rintro ⟨m,k⟩
  rw [hB, measureReal_B]
  exact (measureReal_inter_le C n j m k).trans_eq
    (mass_product _ _ (card_H_pos n) (card_H_pos m))

/-- The extra square-root gain comes from the weighted coordinate indexed
by the very B side on which one integrates. -/
theorem norm_right
    (hB : ∀ n j, D.B ⟨n,j⟩ = B C n j)
    (hw : ∀ n j, D.w ⟨n,j⟩ = Real.sqrt (d (n+1)))
    (n : ℕ) (j : Rect n) :
    ‖rectForm D C n j‖ ≤ (16 / d (n+1) : ℝ) *
      (Real.sqrt (1 / (2 * count n)) / Real.sqrt (d (n+1))) := by
  have hc : 0 ≤ (16 / d (n+1) : ℝ) := by positivity
  rw [rectForm_eq]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  have haux (s : Set Ω) (hs : MeasurableSet s) (h : D.B ⟨n,j⟩ = s) :
      ‖D.integral hs‖ ≤ Real.sqrt (μ.real s) / D.w ⟨n,j⟩ := by
    subst s
    exact D.norm_integral_B_le _
  simpa only [hw, measureReal_B, count] using
    haux (B C n j) (measurableSet_B C n j) (hB n j)

variable (hB : ∀ n j, D.B ⟨n,j⟩ = B C n j)
    (hw : ∀ n j, D.w ⟨n,j⟩ = Real.sqrt (d (n+1)))

include hB hw in
/-- The levelwise nuclear costs are bounded by 32 times the majorant norm
divided by the square root of the separating family size. -/
theorem rectangle_cost :
    Summable (fun n => ∑ j : Rect n, ‖rectForm D C n j‖ * ‖rectVec D C n j‖) :=
  sum_cost (fun n j => ‖rectVec D C n j‖) (fun n j => ‖rectForm D C n j‖)
    (fun n j => norm_nonneg (rectVec D C n j))
    (fun n j => (rectForm D C n j).opNorm_nonneg) D.bound
    (norm_left D C hB) (norm_right D C hB hw)

def levels : Levels D.X Prefix Rect where
  cell := cellVec D
  integral := cellForm D
  left := rectVec D C
  right := rectForm D C
  cell_nonneg _ := D.indic_nonneg _
  left_nonneg _ _ := D.indic_nonneg _
  mass := mass D 0
  disjoint := rect_zero D C
  cost := rectangle_cost D C hB hw

/-- The concrete incidence calculation on each transition of the product. -/
def incidence (n : ℕ) : (levels D C hB hw).Cover n where
  parent := parent
  a := a C n
  b := b C n
  ha := a_nonneg C n
  hb := b_nonneg C n
  cell_pos _ := D.indic_nonneg _
  int_pos i := D.integral_mono (measurableSet_cell (n+1) i)
  split_cell := split_cell D n
  split_int := split_integral D n
  split_left := split_left D C n
  split_right := split_right D C n
  cover := cover C n

theorem positive_drop : (levels D C hB hw).Drop :=
  (levels D C hB hw).drop (incidence D C hB hw)

theorem compact_diagonal (hmap : HasMetricApproximationProperty D.X) :
    (levels D C hB hw).Vanishes := by
  classical
  obtain ⟨R, hfin, hc, hpt⟩ := net_of_map hmap
  exact (levels D C hB hw).compact_diagonal hfin hc hpt D.bound_pos.le
    (signed_cells D) (signed_forms D) (fun _ => Real.sqrt_nonneg _) cell_null (cell_norm D)

end BL.A1.Apply
