import Lean_Code.Approximation.Weighted.Lattice

/-! # The norm formula and pointwise bounds on weighted tuples -/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BL.A1.Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable (D : Weighted μ I)

theorem hasSum_option {f : Option I → ℝ} {a : ℝ} (h : HasSum (fun i => f (some i)) a) :
    HasSum f (f none + a) := by
  rw [add_comm]
  apply (Equiv.optionEquivSumPUnit.{0} I).symm.hasSum_iff.mp
  apply HasSum.sum
  · exact h
  · exact hasSum_unique (fun _ : PUnit => f none)

theorem norm_coord (x : D.X) (i : I) :
    ‖x.val (some i)‖ = D.w i * ‖cut μ (D.meas i) (D.ι x)‖ := by
  rw [D.coord, norm_smul, Real.norm_of_nonneg (D.pos i).le]

theorem weighted_le (x : D.X) (i : I) :
    D.w i * ‖cut μ (D.meas i) (D.ι x)‖ ≤ ‖x‖ := by
  rw [← D.norm_coord]
  exact lp.norm_apply_le_norm D.exponent_ne_zero x.val (some i)

theorem weighted_summable (x : D.X) :
    Summable fun i => (D.w i * ‖cut μ (D.meas i) (D.ι x)‖) ^ D.p := by
  have h := ((lp.memℓp x.val).summable D.exponent_pos).comp_injective (Option.some_injective I)
  simpa only [Function.comp_def, D.exponent_real, D.norm_coord] using h

theorem norm_formula (x : D.X) : ‖x‖ ^ D.p =
    ‖D.ι x‖ ^ D.p + ∑' i, (D.w i * ‖cut μ (D.meas i) (D.ι x)‖) ^ D.p := by
  have h := lp.hasSum_norm D.exponent_pos x.val
  rw [D.exponent_real] at h
  apply h.unique
  apply hasSum_option (f := fun i => ‖x.val i‖ ^ D.p)
  simp_rw [D.norm_coord]
  exact (D.weighted_summable x).hasSum

theorem tuple_mem_iff (f : H μ) : Memℓp (D.tuple f) D.exponent ↔
    Summable fun i => (D.w i * ‖cut μ (D.meas i) f‖) ^ D.p := by
  rw [memℓp_gen_iff D.exponent_pos, D.exponent_real]
  have he (i : I) : ‖D.tuple f (some i)‖ = D.w i * ‖cut μ (D.meas i) f‖ := by
    rw [tuple, norm_smul, Real.norm_of_nonneg (D.pos i).le]
  constructor
  · intro h
    simpa only [Function.comp_def, he] using h.comp_injective (Option.some_injective I)
  · intro h
    have h' : Summable fun i => ‖D.tuple f (some i)‖ ^ D.p := by
      simpa only [he] using h
    exact (hasSum_option (f := fun i => ‖D.tuple f i‖ ^ D.p) h'.hasSum).summable

/-- The coordinatewise majorant of the image of the constant one. -/
def majorant : lp (fun _ : Option I => ℝ) D.exponent := by
  let f : Option I → ℝ := fun o => o.elim 1 fun i => D.w i * Real.sqrt (μ.real (D.B i))
  refine ⟨f, (memℓp_gen_iff D.exponent_pos).mpr ?_⟩
  have he (i : I) : ‖f (some i)‖ = D.w i * Real.sqrt (μ.real (D.B i)) :=
    Real.norm_of_nonneg (mul_nonneg (D.pos i).le (Real.sqrt_nonneg _))
  have hs : Summable fun i => ‖f (some i)‖ ^ D.exponent.toReal := by
    simpa only [he, D.exponent_real] using D.summable
  exact (hasSum_option (f := fun i => ‖f i‖ ^ D.exponent.toReal) hs.hasSum).summable

def bound : ℝ := ‖D.majorant‖

theorem one_le_bound : 1 ≤ D.bound := by
  have he : ‖D.majorant none‖ = 1 := norm_one
  exact he.ge.trans (lp.norm_apply_le_norm D.exponent_ne_zero D.majorant none)

theorem bound_pos : 0 < D.bound := zero_lt_one.trans_le D.one_le_bound

/-- Simultaneous coordinate bounds yield the combined weighted estimate. -/
theorem norm_le_of_cuts (x : D.X) {C : ℝ} (hC : 0 ≤ C) (h0 : ‖D.ι x‖ ≤ C)
    (hB : ∀ i, ‖cut μ (D.meas i) (D.ι x)‖ ≤ C * Real.sqrt (μ.real (D.B i))) :
    ‖x‖ ≤ C * D.bound := by
  have h : ‖x.val‖ ≤ ‖C • D.majorant‖ := by
    apply lp.norm_mono D.exponent_ne_zero
    intro o
    change ‖x.val o‖ ≤ ‖C * D.majorant o‖
    refine le_trans ?_ (Real.le_norm_self _)
    cases o with
    | none =>
      change ‖D.ι x‖ ≤ C * 1
      simpa only [mul_one] using h0
    | some i =>
      change ‖x.val (some i)‖ ≤ C * (D.w i * Real.sqrt (μ.real (D.B i)))
      rw [D.norm_coord, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hB i) (D.pos i).le
  rw [norm_smul, Real.norm_of_nonneg hC] at h
  exact h

end BL.A1.Weighted
