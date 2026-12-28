import Lean_Code.Dyadic.Z.Polar

/-! # Cell means as scaled Lᵖ norms -/

open Filter Topology MeasureTheory Finset
open scoped BL ENNReal
noncomputable section
namespace BL.Q6
open Q8

def coeffAt (p : ℝ) (c : Cell) := mesh c.1 ^ (1 / 2 - 1 / p)
def cellLp (p : ℝ) (c : Cell) (x : IntegrableSpace) :=
  eLpNorm (⇑x) (ENNReal.ofReal p) (μI.restrict (region c))

theorem coeffAt_pos (p : ℝ) (c : Cell) : 0 < coeffAt p c :=
  Real.rpow_pos_of_pos (mesh_pos _) _

theorem cellLp_cut (p : ℝ) (c : Cell) (x : IntegrableSpace) :
    eLpNorm (⇑(cut (region_measurable c) x)) (ENNReal.ofReal p) μI = cellLp p c x := by
  rw [eLpNorm_congr_ae (cut_ae _ _),eLpNorm_indicator_eq_eLpNorm_restrict (region_measurable c)]
  rfl

theorem cellLp_finite {p : ℝ} {x : IntegrableSpace} (hx : HasPower p x) (c : Cell) :
    cellLp p c x ≠ ∞ := (hx.restrict _).2.ne

theorem localMass_eq {p : ℝ} (hp : 0 < p) {x : IntegrableSpace} (hx : HasPower p x)
    (c : Cell) : localMass p c x = coeffAt p c * (cellLp p c x).toReal := by
  have hn : 0 ≤ ∫ t in region c, ‖x t‖ ^ p ∂μI := integral_nonneg fun _ => by positivity
  rw [cellLp, (hx.restrict _).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (by positivity), localMass,Real.div_rpow hn (mesh_pos _).le,
    coeffAt,Real.rpow_sub (mesh_pos _),Real.sqrt_eq_rpow,one_div p]
  ring

theorem localMass_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {x : IntegrableSpace} (hx : HasPower q x) (c : Cell) :
    localMass p c x ≤ localMass q c x := by
  have hq := hp.trans_le hpq
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hpq)
    (hx.restrict (region c)).1
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal hq.le] at he
  have hb : 0 ≤ 1 / p - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (cellLp_finite hx c)
    (ENNReal.rpow_ne_top_of_nonneg hb (measure_ne_top _ _))) he
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    show (μI (region c)).toReal = mesh c.1 from region_mass c] at ht
  rw [localMass_eq hp (hx.mono_exponent (ENNReal.ofReal_le_ofReal hpq)),
    localMass_eq hq hx]
  refine le_trans (mul_le_mul_of_nonneg_left ht (coeffAt_pos p c).le) ?_
  rw [mul_left_comm,mul_comm (coeffAt p c)]
  unfold coeffAt
  rw [← Real.rpow_add (mesh_pos _), show (1/p - 1/q) + (1/2 - 1/p) = 1/2 - 1/q by ring]
  exact le_of_eq (mul_comm _ _)


theorem localMass_one (c : Cell) (x : IntegrableSpace) : localMass 1 c x = mass c x := by
  rw [localMass,mass,cut_norm_eq,one_div_one,Real.rpow_one]
  simp only [Real.rpow_one]
  have hm := mesh_pos c.1
  field_simp
  rw [Real.sq_sqrt hm.le, mul_comm]

theorem localMass_two (c : Cell) (x : IntegrableSpace) :
    localMass 2 c x ^ 2 = ∫ t in region c, ‖x t‖ ^ 2 ∂μI := by
  rw [localMass, ← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt (mesh_pos _).le,
    Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => by positivity) (mesh_pos _).le),
    mul_div_cancel₀ _ (mesh_pos _).ne']
  simp

theorem two_power (z : SquareSpace) : HasPower 2 (toOne 2 z) := by
  unfold HasPower
  rw [ENNReal.ofReal_ofNat]
  exact (memLp_congr_ae (toOne_ae 2 _)).mpr (Lp.memLp _)

theorem power_of_two (z : SquareSpace) (k : ℕ) : HasPower (power k) (toOne 2 z) :=
  (two_power z).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith [power_le k]))

theorem mass_le_local (k : ℕ) (c : Cell) {x : IntegrableSpace} (hx : HasPower (power k) x) :
    mass c x ≤ localMass (power k) c x := by
  rw [← localMass_one]
  exact localMass_mono zero_lt_one (power_one k).le hx c

theorem localMass_add {p : ℝ} (hp : 1 ≤ p) {x y : IntegrableSpace}
    (hx : HasPower p x) (hy : HasPower p y) (c : Cell) :
    localMass p c (x+y) ≤ localMass p c x + localMass p c y := by
  have hh : HasPower p (x+y) :=
    (memLp_congr_ae (Lp.coeFn_add x y)).mpr (hx.add hy)
  have hp0 := zero_lt_one.trans_le hp
  rw [localMass_eq hp0 hh,localMass_eq hp0 hx,localMass_eq hp0 hy, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (coeffAt_pos ..).le
  have h := eLpNorm_add_le (hx.restrict (region c)).1 (hy.restrict (region c)).1
    (ENNReal.one_le_ofReal.mpr hp)
  rw [cellLp, eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_add x y))]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨cellLp_finite hx c,cellLp_finite hy c⟩) h).trans_eq
    (ENNReal.toReal_add (cellLp_finite hx c) (cellLp_finite hy c))

end BL.Q6
