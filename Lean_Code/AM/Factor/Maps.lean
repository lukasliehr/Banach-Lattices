import Lean_Code.AM.Factor.Model

/-! # The finite linear section and retraction, with uniform constants -/

open scoped RealInnerProductSpace
noncomputable section

namespace BL.Q1.Model

variable {N : ℕ}

def J : V N →ₗ[ℝ] F N where
  toFun z i := match i with
    | none => z none • basis none + β N • ∑ k : Fin N, z (some (k,1)) • basis (some k)
    | some k => z (some (k,0)) • basis none + z (some (k,1)) • basis (some k)
  map_add' x y := by
    funext i
    cases i <;> simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add] <;> abel
  map_smul' c z := by
    funext i
    cases i with
    | none =>
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, smul_add, mul_smul,
        Finset.smul_sum, smul_comm (β N) c]
    | some k =>
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, smul_add, mul_smul]

def B : F N →ₗ[ℝ] V N where
  toFun y i := match i with
    | none => ⟪basis none, y none⟫
    | some (k,j) => if j = 0 then ⟪basis none, y (some k)⟫ else ⟪basis (some k), y (some k)⟫
  map_add' x y := by
    funext i
    rcases i with _ | ⟨k,j⟩
    · simp [inner_add_right]
    · by_cases h : j = 0 <;> simp [h, inner_add_right]
  map_smul' c x := by
    funext i
    rcases i with _ | ⟨k,j⟩
    · simp [real_inner_smul_right]
    · by_cases h : j = 0 <;> simp [h, real_inner_smul_right]

lemma J_none (z : V N) : J z none = z none • basis none +
    β N • ∑ k : Fin N, z (some (k,1)) • basis (some k) := rfl
lemma J_some (z : V N) (k : Fin N) : J z (some k) =
    z (some (k,0)) • basis none + z (some (k,1)) • basis (some k) := rfl

lemma B_none (y : F N) : B y none = ⟪basis none, y none⟫ := rfl
lemma B_zero (y : F N) (k : Fin N) : B y (some (k,0)) = ⟪basis none, y (some k)⟫ := rfl
lemma B_one (y : F N) (k : Fin N) : B y (some (k,1)) = ⟪basis (some k), y (some k)⟫ := rfl

private lemma first_coordinate (z : V N) : ⟪basis none, J z none⟫ = z none := by
  simp [J_none, inner_add_right, real_inner_smul_right, inner_sum, basis_inner, basis_norm]

private lemma extra_coordinate (z : V N) (k : Fin N) :
    ⟪basis (some k), J z none⟫ = β N * z (some (k,1)) := by
  simp [J_none, inner_add_right, real_inner_smul_right, inner_sum, basis_inner]

theorem left_inverse (z : V N) : B (J z) = z := by
  funext i
  rcases i with _ | ⟨k,j⟩
  · exact first_coordinate z
  · fin_cases j <;> simp [B_zero, B_one, J_some, inner_add_right, real_inner_smul_right, basis_inner, basis_norm]

private lemma sq_none (z : V N) :
    ‖J z none‖^2 = z none ^ 2 + β N ^ 2 * ∑ k, z (some (k,1)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [J_none]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, first_coordinate, sum_inner]
  simp only [real_inner_smul_left, extra_coordinate, Finset.mul_sum, sq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sq_some (z : V N) (k : Fin N) :
    ‖J z (some k)‖^2 = z (some (k,0))^2 + z (some (k,1))^2 := by
  rw [← real_inner_self_eq_norm_sq, J_some]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    basis_inner, sq]
  simp

private lemma beta_sq_mul (hN : 0 < N) : β N ^ 2 * (N : ℝ) = 1 := by
  rw [β, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ (by positivity)]

theorem norm_J (hN : 0 < N) (z : V N) : ‖J z‖ ≤ Real.sqrt 2 * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  cases i with
  | none =>
    have hs : ∑ k : Fin N, z (some (k,1)) ^ 2 ≤ N * ‖z‖ ^ 2 := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (s := Finset.univ) (fun k _ => coord_sq_le z (some (k,1)))
    rw [sq_none, two_mul]
    refine add_le_add (coord_sq_le _ _) ?_
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq
      (by rw [← mul_assoc, beta_sq_mul hN, one_mul])
  | some k =>
    rw [sq_some, two_mul]
    exact add_le_add (coord_sq_le _ _) (coord_sq_le _ _)

theorem norm_B (y : F N) : ‖B y‖ ≤ ‖y‖ := by
  have he (i j : Option (Fin N)) : ‖⟪basis i, y j⟫‖ ≤ ‖y‖ := by
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    rw [basis_norm, one_mul]
    exact norm_le_pi_norm _ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (_ | ⟨k,j⟩)
  · exact he none none
  · fin_cases j
    · exact he none (some k)
    · exact he (some k) (some k)

end BL.Q1.Model
