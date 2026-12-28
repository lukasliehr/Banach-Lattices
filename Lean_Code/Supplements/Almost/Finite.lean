import Lean_Code.AM.Factor

/-!
# Rescaling the distinguished component of the octagon model

Only the component indexed by `none` is rescaled. The other components
remain two-dimensional orthogonal projections. The sum of the squares
of the off-diagonal coefficients in the first component is one.
-/

open scoped RealInnerProductSpace
noncomputable section

namespace BL.Q1.Almost

open Model

structure Weight where
  a : ℝ
  pos : 0 < a
  le : a ≤ 1

variable {N : ℕ} (w : Weight)

/-- Scale one coordinate in a family, leaving all the others unchanged. -/
def scale {ι Z : Type} [AddCommGroup Z] [Module ℝ Z] (r : ℝ) :
    (Option ι → Z) →ₗ[ℝ] (Option ι → Z) where
  toFun x i := match i with
    | none => r • x none
    | some j => x (some j)
  map_add' x y := by funext i; cases i <;> simp [smul_add]
  map_smul' c x := by funext i; cases i <;> simp [smul_comm r c]

@[simp] theorem scale_none {ι Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (r : ℝ) (x : Option ι → Z) : scale r x none = r • x none := rfl
@[simp] theorem scale_some {ι Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (r : ℝ) (x : Option ι → Z) (j : ι) : scale r x (some j) = x (some j) := rfl

theorem scale_inv {ι Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (x : Option ι → Z) : scale w.a (scale w.a⁻¹ x) = x := by
  funext i
  cases i <;> simp [smul_smul, w.pos.ne']

theorem inv_scale {ι Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (x : Option ι → Z) : scale w.a⁻¹ (scale w.a x) = x := by
  funext i
  cases i <;> simp [smul_smul, w.pos.ne']

theorem scale_bound (y : F N) : ‖scale w.a y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  rintro (_|k)
  · rw [scale_none, norm_smul, Real.norm_of_nonneg w.pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) w.le).trans (norm_le_pi_norm _ _)
  · exact norm_le_pi_norm y (some k)

theorem inv_bound (y : F N) : ‖scale w.a⁻¹ y‖ ≤ w.a⁻¹ * ‖y‖ := by
  have ha := w.pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro (_|k)
  · rw [scale_none, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity)
  · exact (norm_le_pi_norm y (some k)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ ha |>.mpr w.le))

theorem scale_abs (r : ℝ) (hr : 0 ≤ r) (y : F N) : scale r |y| = |scale r y| := by
  funext i
  rcases i with _|k
  · apply PiLp.ext
    intro p
    change r * |y none p| = |r * y none p|
    rw [abs_mul, abs_of_nonneg hr]
  · rfl

/-- The diagonal commutes with the coordinate retraction. -/
theorem read_scale (r : ℝ) (y : F N) : B (scale r y) = scale r (B y) := by
  funext i
  rcases i with _|⟨k,j⟩
  · rw [B_none, scale_none, scale_none, B_none, real_inner_smul_right, smul_eq_mul]
  · rfl

private theorem first_sq (z : V N) :
    ‖J z none‖^2 = z none ^ 2 + β N ^ 2 * ∑ k, z (some (k,1)) ^ 2 := by
  have h0 : ⟪basis none, J z none⟫ = z none := congrFun (left_inverse z) none
  have h1 (k : Fin N) : ⟪basis (some k), J z none⟫ = β N * z (some (k,1)) := by
    simp [J_none, inner_add_right, real_inner_smul_right, inner_sum, basis_inner]
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [J_none]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h0, sum_inner]
  simp only [real_inner_smul_left, h1, Finset.mul_sum, sq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pair_sq (z : V N) (k : Fin N) :
    ‖J z (some k)‖^2 = z (some (k,0))^2 + z (some (k,1))^2 := by
  rw [← real_inner_self_eq_norm_sq, J_some]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    basis_inner, sq]
  simp

private theorem first_bound (hN : 0 < N) (z : V N) (M : ℝ)
    (h : ∀ k, z (some (k,1)) ^ 2 ≤ M ^ 2) :
    ‖scale w.a (J z) none‖^2 ≤ (w.a * z none)^2 + w.a^2 * M^2 := by
  have hb : β N ^ 2 * (N : ℝ) = 1 := by
    rw [β, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ (by positivity)]
  have hs : ∑ k : Fin N, z (some (k,1)) ^ 2 ≤ N * M ^ 2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  rw [scale_none, norm_smul, Real.norm_of_nonneg w.pos.le, mul_pow, first_sq, mul_add,
    mul_pow]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq
      (by rw [← mul_assoc, hb, one_mul])) (sq_nonneg _))

/-- The finite cube uses the reciprocal weight at its first coordinate. -/
theorem finite_row (hN : 0 < N) (z : V N) :
    ‖z‖ ≤ ‖scale w.a (J (scale w.a⁻¹ z))‖ ∧
      ‖scale w.a (J (scale w.a⁻¹ z))‖ ≤ Real.sqrt 2 * ‖z‖ := by
  constructor
  · have h := norm_B (scale w.a (J (scale w.a⁻¹ z)))
    rwa [read_scale, left_inverse, scale_inv] at h
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), two_mul]
    rcases i with _|k
    · refine (first_bound w hN (scale w.a⁻¹ z) ‖z‖ (fun k => coord_sq_le z (some (k,1)))).trans ?_
      rw [scale_none, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w.pos.ne', one_mul]
      exact add_le_add (coord_sq_le _ _) (mul_le_of_le_one_left (sq_nonneg _)
        (by simpa using pow_le_pow_left₀ w.pos.le w.le 2))
    · rw [scale_some, pair_sq, scale_some, scale_some]
      exact add_le_add (coord_sq_le _ _) (coord_sq_le _ _)

/-- At a pattern the active component has the Euclidean norm of the
parameter and dominates the smaller, rescaled first component. -/
theorem pattern_row (s : Fin 3) (k : Fin N) (t : Plane) :
    ‖t‖ ≤ ‖scale w.a (J (A s k t))‖ ∧
      ‖scale w.a (J (A s k t))‖ ≤ Real.sqrt 2 * ‖t‖ := by
  have h : ‖J (A s k t) (some k)‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 := by
    rw [pair_sq, A_zero, A_one, frame_sq]
  constructor
  · refine le_trans ?_ (norm_le_pi_norm (scale w.a (J (A s k t))) (some k))
    rw [scale_some]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [h, Real.norm_eq_abs, sq_abs]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · refine (scale_bound w _).trans ?_
    have hu : ‖J (A s k t) (some k)‖ ≤ Real.sqrt 2 * ‖t‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [h, mul_pow, Real.sq_sqrt (by norm_num), two_mul]
      exact add_le_add (coord_sq_le _ _) (coord_sq_le _ _)
    rw [← profile_lin, profile_apply, place_some, if_pos rfl] at hu
    rw [← profile_lin, profile_apply]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro (_|l)
    · rw [place_none, norm_smul, Real.norm_of_nonneg (beta_pos (Fin.pos k)).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (beta_le_one (Fin.pos k))).trans hu
    · rw [place_some]
      split
      · exact hu
      · rw [norm_zero]
        positivity

private theorem pair_bound (y : F N) (k : Fin N) :
    ‖J (B y) (some k)‖ ≤ ‖y (some k)‖ := by
  let z := J (B y) (some k)
  have he : ⟪z, y (some k)⟫ = ‖z‖^2 := by
    unfold z
    rw [pair_sq, J_some, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      B_zero, B_one, sq, sq]
  have hi := real_inner_le_norm z (y (some k))
  rw [he] at hi
  change ‖z‖ ≤ _
  nlinarith [norm_nonneg (y (some k))]

theorem projection_bound (hN : 0 < N) (y : F N) :
    ‖scale w.a (J (B y))‖ ≤ (1 + w.a) * ‖scale w.a y‖ := by
  have ha := w.pos
  have hh (i : I N) := coord_sq_le (B (scale w.a y)) i
  simp only [read_scale] at hh
  have hs (i : I N) : (scale w.a (B y) i)^2 ≤ ‖scale w.a y‖^2 := by
    have hu := norm_B (scale w.a y)
    rw [read_scale] at hu
    exact (hh i).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (_|k)
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine (first_bound w hN (B y) ‖scale w.a y‖ (fun k => hs (some (k,1)))).trans ?_
    have h0 := hs none
    rw [scale_none, smul_eq_mul] at h0
    rw [mul_pow (1 + w.a)]
    refine (add_le_add_left h0 (w.a^2 * ‖scale w.a y‖^2)).trans ?_
    nlinarith [mul_nonneg ha.le (sq_nonneg ‖scale w.a y‖)]
  · rw [scale_some]
    exact (pair_bound y k).trans ((norm_le_pi_norm (scale w.a y) (some k)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right ha.le)))

end BL.Q1.Almost
