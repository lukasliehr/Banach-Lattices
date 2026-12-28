import Lean_Code.AM.Factor.Defs

/-! # Exact two-dimensional estimates for the three patterns -/

namespace BL.Q1

theorem half_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]

theorem frame_sq (s : Fin 3) (t : Plane) :
    (t ⬝ᵥ u s)^2 + (t ⬝ᵥ v s)^2 = t 0 ^ 2 + t 1 ^ 2 := by
  fin_cases s
  · simp [u, v, dotProduct, Fin.sum_univ_two]
  · change (t ⬝ᵥ u 1)^2 + (t ⬝ᵥ v 1)^2 = _
    simp only [u, v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * (t 0 ^ 2 + t 1 ^ 2) * half_sq
  · simp [u, v, dotProduct, Fin.sum_univ_two, add_comm]

theorem coord_sq_le {α : Type*} [Fintype α] (x : α → ℝ) (i : α) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) 2

variable {N : ℕ} (s : Fin 3) (k : Fin N) (t : Plane)

theorem norm_A_euclidean : ‖A s k t‖ ≤ Real.sqrt (t 0 ^ 2 + t 1 ^ 2) := by
  have h0 := Real.le_sqrt_of_sq_le (show |t ⬝ᵥ u s| ^ 2 ≤ t 0 ^ 2 + t 1 ^ 2 by
    rw [sq_abs, ← frame_sq s t]
    exact le_add_of_nonneg_right (sq_nonneg _))
  have h1 := Real.le_sqrt_of_sq_le (show |t ⬝ᵥ v s| ^ 2 ≤ t 0 ^ 2 + t 1 ^ 2 by
    rw [sq_abs, ← frame_sq s t]
    exact le_add_of_nonneg_left (sq_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  rintro (_ | ⟨l,j⟩)
  · rw [Real.norm_eq_abs, A_none, abs_mul, abs_of_pos (beta_pos (Fin.pos k))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (beta_le_one (Fin.pos k))).trans h0
  · by_cases h : l = k
    · subst l
      rw [Real.norm_eq_abs]
      fin_cases j
      · exact (congrArg abs (A_zero s k t)).trans_le h0
      · exact (congrArg abs (A_one s k t)).trans_le h1
    · rw [A_other s k t j h, norm_zero]
      exact Real.sqrt_nonneg _

theorem norm_A_sq_le : ‖A s k t‖ ^ 2 ≤ t 0 ^ 2 + t 1 ^ 2 :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).mp (norm_A_euclidean s k t)

theorem norm_A_le : ‖A s k t‖ ≤ Real.sqrt 2 * ‖t‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [norm_A_sq_le s k t, coord_sq_le t 0, coord_sq_le t 1]

theorem norm_A_unit_le (i : Fin 2) : ‖A s k (Pi.single i 1)‖ ≤ 1 := by
  have h := norm_A_sq_le s k (Pi.single i 1)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  fin_cases i <;> simpa [Pi.single_apply] using h

theorem le_norm_A : ‖t‖ ≤ Real.sqrt 2 * ‖A s k t‖ := by
  have hu := coord_sq_le (A s k t) (some (k,0))
  have hv := coord_sq_le (A s k t) (some (k,1))
  rw [A_zero] at hu
  rw [A_one] at hv
  have he := add_le_add hu hv
  rw [frame_sq] at he
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
  fin_cases i
  · change t 0 ^ 2 ≤ _
    linarith [sq_nonneg (t 1)]
  · change t 1 ^ 2 ≤ _
    linarith [sq_nonneg (t 0)]

theorem le_norm_A_zero : ‖t‖ ≤ ‖A 0 k t‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := norm_le_pi_norm (A 0 k t) (some (k,i))
  fin_cases i <;> simpa [u, v, dotProduct, Fin.sum_univ_two] using h

end BL.Q1
