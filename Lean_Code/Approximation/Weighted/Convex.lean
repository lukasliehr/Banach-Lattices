import Lean_Code.Approximation.Weighted.Norm

/-! # A Clarkson inequality for the weighted diagonal -/

open MeasureTheory
noncomputable section

namespace BL.A1.Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable (D : Weighted μ I)

private theorem square_rpow {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    (a ^ 2) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_natCast_mul ha 2]
  congr 1
  norm_num; ring

/-- Apply the parallelogram identity at exponent two and scalar convexity
at exponent p/2. -/
private theorem clarkson_coordinate (p : ℝ) (hp : 2 < p) (x y : H μ) :
    ‖x + y‖ ^ p + ‖x - y‖ ^ p ≤ 2 ^ p * ((‖x‖ ^ p + ‖y‖ ^ p) / 2) := by
  have hq : 1 ≤ p / 2 := by linarith
  have hconv := (convexOn_rpow hq).2
    (Set.mem_Ici.mpr (sq_nonneg ‖x‖))
    (Set.mem_Ici.mpr (sq_nonneg ‖y‖))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, square_rpow (norm_nonneg _)] at hconv
  have havg : ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) ^ (p / 2) ≤ (‖x‖ ^ p + ‖y‖ ^ p) / 2 := by
    rw [show (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 =
        1 / 2 * ‖x‖ ^ 2 + 1 / 2 * ‖y‖ ^ 2 by ring,
      show (‖x‖ ^ p + ‖y‖ ^ p) / 2 =
        1 / 2 * ‖x‖ ^ p + 1 / 2 * ‖y‖ ^ p by ring]
    exact hconv
  calc
    ‖x + y‖ ^ p + ‖x - y‖ ^ p =
        (‖x + y‖ ^ 2) ^ (p / 2) + (‖x - y‖ ^ 2) ^ (p / 2) := by
      rw [square_rpow (norm_nonneg _), square_rpow (norm_nonneg _)]
    _ ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) ^ (p / 2) :=
      Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) hq
    _ = (2 : ℝ) ^ p * (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) ^ (p / 2)) := by
      rw [parallelogram_law_with_norm ℝ x y,
        show 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) =
          2 ^ 2 * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) by ring,
        Real.mul_rpow (by positivity) (by positivity), square_rpow (by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_left havg (by positivity)

/-- The same estimate holds in the full ambient sum and hence on the graph. -/
theorem clarkson_ambient (x y : D.Ambient) :
    ‖x + y‖ ^ D.p + ‖x - y‖ ^ D.p ≤ 2 ^ D.p * ((‖x‖ ^ D.p + ‖y‖ ^ D.p) / 2) := by
  have hs (z : D.Ambient) : HasSum (fun i => ‖z i‖ ^ D.p) (‖z‖ ^ D.p) := by
    simpa only [D.exponent_real] using lp.hasSum_norm D.exponent_pos z
  exact hasSum_le (fun i => clarkson_coordinate D.p D.hp (x i) (y i))
    ((hs (x + y)).add (hs (x - y))) ((((hs x).add (hs y)).div_const 2).mul_left _)

theorem clarkson (x y : D.X) :
    ‖x + y‖ ^ D.p + ‖x - y‖ ^ D.p ≤ 2 ^ D.p * ((‖x‖ ^ D.p + ‖y‖ ^ D.p) / 2) :=
  D.clarkson_ambient x.val y.val

instance ambientUniformConvex : UniformConvexSpace D.Ambient where
  uniform_convex := by
    intro ε hε
    let a : ℝ := max 0 (2 ^ D.p - ε ^ D.p)
    have ha : 0 ≤ a := le_max_left _ _
    have hb : a ^ D.p⁻¹ < 2 := by
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha _) (by norm_num) D.p_pos,
        Real.rpow_inv_rpow ha D.p_pos.ne']
      exact max_lt (by positivity) (sub_lt_self _ (Real.rpow_pos_of_pos hε _))
    refine ⟨2 - a ^ D.p⁻¹, sub_pos.mpr hb, ?_⟩
    intro x hx y hy hxy
    rw [sub_sub_cancel, ← Real.rpow_le_rpow_iff (norm_nonneg _)
      (Real.rpow_nonneg ha _) D.p_pos, Real.rpow_inv_rpow ha D.p_pos.ne']
    have h := D.clarkson_ambient x y
    rw [hx, hy, Real.one_rpow, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one] at h
    exact (le_sub_iff_add_le.mpr ((add_le_add_right
      (Real.rpow_le_rpow hε.le hxy D.p_pos.le) _).trans h)).trans (le_max_right _ _)

instance uniformConvex : UniformConvexSpace D.X where
  uniform_convex := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := UniformConvexSpace.uniform_convex (E := D.Ambient) hε
    exact ⟨δ, hδ, fun x hx y hy hxy => h (x := x.val) hx (y := y.val) hy hxy⟩

end BL.A1.Weighted
