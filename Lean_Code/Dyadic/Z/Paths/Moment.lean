import Lean_Code.Dyadic.Z.Defs

/-!
# Two convexity estimates for the child means

At exponent r = 2/p, equal weights give energy monotonicity. The
weights 3/4 and 1/4 instead charge less than one unit to the child
followed along the path.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q6.Paths
open BL.Q8

private theorem factor_bound {r : ℝ} (h : 4/3 ≤ r) :
    (2/3 : ℝ) ^ r ≤ 3/5 := by
  apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 2/3) (by norm_num) h).trans
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2/3),
    show (4/3:ℝ) * (↑(3:ℕ) : ℝ) = (↑(4:ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  norm_num

theorem equal {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a+b)/2) ^ r ≤ (a ^ r + b ^ r)/2 := by
  have he := (convexOn_rpow hr).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at he
  rw [show (a+b)/2 = (1/2)*a + (1/2)*b by ring]
  linarith

theorem weighted {r a b : ℝ} (hr : 4/3 ≤ r) (hr' : r ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a+b)/2) ^ r ≤ 9/20 * a ^ r + b ^ r := by
  have he := (convexOn_rpow (show 1 ≤ r by linarith)).2
    (mem_Ici.mpr (show 0 ≤ (2/3)*a by positivity))
    (mem_Ici.mpr (show 0 ≤ 2*b by positivity))
    (show (0:ℝ) ≤ 3/4 by norm_num) (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at he
  rw [show (a+b)/2 = 3/4*(2/3*a) + 1/4*(2*b) by ring]
  apply he.trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3) ha,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb]
  have h2 : (2:ℝ)^r ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr').trans_eq
    (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right (factor_bound hr) (Real.rpow_nonneg ha r),
    mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hb r)]

def moment (p : ℝ) (x : IntegrableSpace) (c : Cell) :=
  (∫ t in region c, ‖x t‖ ^ p ∂μI) / mesh c.1

theorem moment_nn (p : ℝ) (x : IntegrableSpace) (c : Cell) :
    0 ≤ moment p x c :=
  div_nonneg (integral_nonneg (fun _ => by positivity)) (mesh_pos _).le

theorem mass_sq (p : ℝ) (x : IntegrableSpace) (c : Cell) :
    localMass p c x ^ 2 = mesh c.1 * (moment p x c) ^ (2/p) := by
  change (Real.sqrt (mesh c.1) * moment p x c ^ (1/p)) ^ 2 = _
  rw [mul_pow,Real.sq_sqrt (mesh_pos _).le,← Real.rpow_mul_natCast (moment_nn _ _ _),
    show 1 / p * (↑(2:ℕ) : ℝ) = 2 / p by push_cast; ring]

theorem moment_children {p : ℝ} (hp : 0 ≤ p) {x : IntegrableSpace} (hx : HasPower p x)
    {n : ℕ} (i : Node n) :
    moment p x ⟨n,i⟩ =
      (moment p x ⟨n+1,leftChild i⟩ + moment p x ⟨n+1,rightChild i⟩)/2 := by
  have h : Integrable (fun t => ‖x t‖ ^ p) μI := by
    simpa only [ENNReal.toReal_ofReal hp] using hx.integrable_norm_rpow'
  simp only [moment]
  rw [integral_children i h,← add_div,mesh_succ]
  ring

end BL.Q6.Paths
