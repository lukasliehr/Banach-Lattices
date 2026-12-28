import Lean_Code.AM.Selection.Defs

/-!
# The regular sixteen-gon

Use the real and imaginary parts of the standard additive character.
The chosen five vertices are the first quadrant of the polygon, including
the two endpoints.
-/

open Complex
open scoped Real

noncomputable section

namespace BL.Q5

abbrev G := ZMod 16

/-- All sixteen directions. -/
def u (r : G) : V := ![(ZMod.stdAddChar r).re, (ZMod.stdAddChar r).im]

/-- The five nonnegative directions. -/
def v (s : S) : V := u (s.val : G)

theorem u_re (r : G) : u r 0 = (ZMod.stdAddChar r).re := rfl
theorem u_im (r : G) : u r 1 = (ZMod.stdAddChar r).im := rfl

theorem u_sq (r : G) : (u r 0)^2 + (u r 1)^2 = 1 := by
  rw [u_re, u_im, sq, sq, ← Complex.normSq_apply, ZMod.stdAddChar_apply, Circle.normSq_coe]

theorem norm_u_le (r : G) : ‖u r‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
  rw [Real.norm_eq_abs]
  have h : ‖ZMod.stdAddChar r‖ = 1 := Circle.norm_coe _
  fin_cases i
  · exact (Complex.abs_re_le_norm _).trans_eq h
  · exact (Complex.abs_im_le_norm _).trans_eq h

theorem norm_v_le (s : S) : ‖v s‖ ≤ 1 := norm_u_le _

private theorem angle (j : ℕ) :
    ZMod.stdAddChar (j : G) = Complex.exp (((Real.pi * (j : ℝ) / 8 : ℝ) : ℂ) * I) := by
  have h := ZMod.stdAddChar_coe (N := 16) (j : ℤ)
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

theorem v_nonneg (s : S) (i : Fin 2) : 0 ≤ v s i := by
  have hs : (s.val : ℝ) ≤ 4 := by exact_mod_cast (show s.val ≤ 4 by omega)
  have hl : 0 ≤ Real.pi * s.val / 8 := by positivity
  have hu : Real.pi * s.val / 8 ≤ Real.pi / 2 := by
    linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  unfold v
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, u_re, angle, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hl) hu
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, u_im, angle, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hl (hu.trans (half_le_self Real.pi_pos.le))

theorem u_neg_zero (r : G) : u (-r) 0 = u r 0 := by
  rw [u_re, u_re, AddChar.map_neg_eq_conj, Complex.conj_re]

theorem u_neg_one (r : G) : u (-r) 1 = -(u r 1) := by
  rw [u_im, u_im, AddChar.map_neg_eq_conj, Complex.conj_im]

theorem u_add_zero (r t : G) :
    u (r + t) 0 = u r 0 * u t 0 - u r 1 * u t 1 := by
  simp only [u_re, u_im, AddChar.map_add_eq_mul, Complex.mul_re]

theorem u_add_one (r t : G) :
    u (r + t) 1 = u r 0 * u t 1 + u r 1 * u t 0 := by
  simp only [u_re, u_im, AddChar.map_add_eq_mul, Complex.mul_im]

private theorem quarter : ZMod.stdAddChar (4 : G) = I := by
  have h := angle 4
  norm_num at h
  rw [h, show (Real.pi : ℂ) * 4 / 8 = (Real.pi : ℂ) / 2 by ring]
  exact Complex.exp_pi_div_two_mul_I

theorem u_turn_zero (r : G) : u (r + 4) 0 = -(u r 1) := by
  simp only [u_re, u_im, AddChar.map_add_eq_mul, quarter, Complex.mul_re, I_re, I_im]
  ring

theorem u_turn_one (r : G) : u (r + 4) 1 = u r 0 := by
  simp only [u_re, u_im, AddChar.map_add_eq_mul, quarter, Complex.mul_im, I_re, I_im]
  ring

theorem v_injective : Function.Injective v := by
  intro i j h
  have he : ZMod.stdAddChar (i.val : G) = ZMod.stdAddChar (j.val : G) :=
    Complex.ext (congrFun h 0) (congrFun h 1)
  have hcast : Function.Injective (fun s : S => (s.val : G)) := by decide
  exact hcast (ZMod.injective_stdAddChar he)

/-- Scalar samples at the sixteen vertices. -/
def J : V →ₗ[ℝ] (G → ℝ) where
  toFun x r := x ⬝ᵥ u r
  map_add' x y := by ext r; exact add_dotProduct _ _ _
  map_smul' c x := by ext r; exact smul_dotProduct _ _ _

/-- Projection to the first harmonic coordinates. -/
def B : (G → ℝ) →ₗ[ℝ] V where
  toFun f i := (∑ r, f r * u r i) / 8
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]

theorem J_apply (x : V) (r : G) : J x r = x ⬝ᵥ u r := rfl
theorem B_apply (f : G → ℝ) (i : Fin 2) : B f i = (∑ r, f r * u r i) / 8 := rfl

end BL.Q5
