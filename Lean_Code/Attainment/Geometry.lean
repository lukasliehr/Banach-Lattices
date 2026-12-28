import Mathlib

/-!
The varying three-dimensional norms in the nonattainment example.
We keep the ambient coordinates in the ordinary function type, with
its usual maximum norm, and use an explicit sum for each finite exponent.
-/

open Filter Topology

namespace BL.R7

local notation "V" => Fin 3 → ℝ

/-- The real finite-exponent norm on three scalar coordinates. -/
noncomputable def lpNorm (p : ℝ) (x : V) : ℝ :=
  (∑ i, |x i| ^ p) ^ (1 / p)

theorem lpNorm_nonneg (p : ℝ) (x : V) : 0 ≤ lpNorm p x := by
  unfold lpNorm
  positivity

theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : V) :
    lpNorm p x ^ p = ∑ i, |x i| ^ p := by
  unfold lpNorm
  rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne']

theorem lpNorm_zero {p : ℝ} (hp : 2 ≤ p) : lpNorm p 0 = 0 := by
  have hp0 : 0 < p := by linarith
  simp [lpNorm, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]

theorem lpNorm_mono {p : ℝ} (hp : 2 ≤ p) {x y : V}
    (h : ∀ i, |x i| ≤ |y i|) : lpNorm p x ≤ lpNorm p y := by
  have hp0 : 0 < p := by linarith
  apply (Real.rpow_le_rpow_iff (lpNorm_nonneg _ _) (lpNorm_nonneg _ _) hp0).mp
  rw [lpNorm_rpow hp0, lpNorm_rpow hp0]
  exact Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hp0.le)

theorem lpNorm_smul {p : ℝ} (hp : 2 ≤ p) (c : ℝ) (x : V) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  have hp0 : 0 < p := by linarith
  unfold lpNorm
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.rpow_rpow_inv
    (abs_nonneg _) hp0.ne']

theorem lpNorm_add {p : ℝ} (hp : 2 ≤ p) (x y : V) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y :=
  Real.Lp_add_le Finset.univ x y (by linarith : 1 ≤ p)

theorem norm_le_lpNorm {p : ℝ} (hp : 2 ≤ p) (x : V) :
    ‖x‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := by linarith
  refine (pi_norm_le_iff_of_nonneg (lpNorm_nonneg _ _)).mpr (fun i => ?_)
  rw [Real.norm_eq_abs]
  apply (Real.rpow_le_rpow_iff (abs_nonneg _) (lpNorm_nonneg _ _) hp0).mp
  rw [lpNorm_rpow hp0]
  exact Finset.single_le_sum (f := fun j => |x j| ^ p)
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

theorem lpNorm_eq_zero {p : ℝ} (hp : 2 ≤ p) {x : V} :
    lpNorm p x = 0 ↔ x = 0 := by
  refine ⟨fun h => norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)), ?_⟩
  · exact (norm_le_lpNorm hp x).trans_eq h
  · rintro rfl
    exact lpNorm_zero hp

theorem lpNorm_pos {p : ℝ} (hp : 2 ≤ p) {x : V} (hx : x ≠ 0) : 0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg _ _) (fun h => hx ((lpNorm_eq_zero hp).mp h.symm))

theorem lpNorm_two_sq (x : V) : lpNorm 2 x ^ (2 : ℕ) = x ⬝ᵥ x := by
  rw [← Real.rpow_two, lpNorm_rpow (by norm_num)]
  simp only [dotProduct, Real.rpow_two, sq, abs_mul_abs_self]

/-- Comparison with the Euclidean norm in the unscaled direction. -/
theorem lpNorm_le_two {p : ℝ} (hp : 2 ≤ p) (x : V) :
    lpNorm p x ≤ lpNorm 2 x := by
  have hp0 : 0 < p := by linarith
  have hp' : 1 ≤ p / 2 := by linarith
  have hr (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 : ℝ)) ^ (p / 2) = a ^ p := by
    rw [← Real.rpow_mul ha, show 2 * (p / 2) = p by ring]
  apply (Real.rpow_le_rpow_iff (lpNorm_nonneg _ _) (lpNorm_nonneg _ _) hp0).mp
  rw [lpNorm_rpow hp0, ← hr (lpNorm 2 x) (lpNorm_nonneg _ _),
    lpNorm_rpow (by norm_num : (0 : ℝ) < 2)]
  have he (i : Fin 3) := hr |x i| (abs_nonneg _)
  simp_rw [← he]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact (add_le_add_left (Real.add_rpow_le_rpow_add (by positivity) (by positivity) hp') _).trans
    (Real.add_rpow_le_rpow_add (by positivity) (by positivity) hp')

theorem lpNorm_two_le (x : V) : lpNorm 2 x ≤ 2 * ‖x‖ := by
  have h (i : Fin 3) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) 2
  have hs : lpNorm 2 x ^ (2 : ℕ) ≤ (2 * ‖x‖) ^ (2 : ℕ) := by
    rw [lpNorm_two_sq, dotProduct, Fin.sum_univ_three]
    nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]
  nlinarith [lpNorm_nonneg 2 x, norm_nonneg x]

/-- The dimension factor is needed so that the distortions converge to one. -/
theorem lpNorm_two_le_factor {p : ℝ} (hp : 2 ≤ p) (x : V) :
    lpNorm 2 x ≤ (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p x := by
  have hp0 : 0 < p := by linarith
  have hhalf : 1 ≤ p / 2 := by linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => |x i| ^ (2 : ℝ)) hhalf (fun _ _ => by positivity)
  have he (i : Fin 3) : (|x i| ^ (2 : ℝ)) ^ (p / 2) = |x i| ^ p := by
    rw [← Real.rpow_mul (abs_nonneg _), show 2 * (p / 2) = p by ring]
  simp only [he, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  apply (Real.rpow_le_rpow_iff (lpNorm_nonneg _ _)
    (mul_nonneg (by positivity) (lpNorm_nonneg _ _)) hp0).mp
  rw [Real.mul_rpow (by positivity) (lpNorm_nonneg _ _), lpNorm_rpow hp0,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    show (1 / 2 - 1 / p) * p = p / 2 - 1 by field_simp]
  unfold lpNorm
  rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring]
  exact h

theorem lpNorm_factor_tendsto :
    Tendsto (fun p : ℝ => (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) (𝓝 2) (𝓝 1) := by
  have h : ContinuousAt (fun p : ℝ => (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) 2 := by
    fun_prop (disch := norm_num)
  simpa using h.tendsto

/-- Pairing a vector with its norming vector gives the sum of its powers. -/
theorem lpNorm_dot_self {p : ℝ} (hp : 2 ≤ p) (x : V) :
    x ⬝ᵥ (fun i => x i * |x i| ^ (p - 2)) = lpNorm p x ^ p := by
  have hp0 : 0 < p := by linarith
  rw [lpNorm_rpow hp0, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, ← abs_mul_abs_self (x i), ← sq, ← Real.rpow_two,
    ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hp),
    add_sub_cancel]

/-- A functional norming x for the exponent p is maximal at x throughout
the closed ball of radius lpNorm p x. No exception at x = 0 is necessary. -/
theorem lpNorm_dot_le {p : ℝ} (hp : 2 < p) {x y : V}
    (h : lpNorm p y ≤ lpNorm p x) :
    y ⬝ᵥ (fun i => x i * |x i| ^ (p - 2)) ≤
      x ⬝ᵥ (fun i => x i * |x i| ^ (p - 2)) := by
  let d : V := fun i => x i * |x i| ^ (p - 2)
  let q := Real.conjExponent p
  have hpq : Real.HolderConjugate p q :=
    Real.HolderConjugate.conjExponent (by linarith)
  have he (i : Fin 3) : |d i| ^ q = |x i| ^ p := by
    have h₀ : |d i| = |x i| ^ (p - 1) := by
      unfold d
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm,
        ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 2 + 1 ≠ 0),
        show p - 2 + 1 = p - 1 by ring]
    rw [h₀, ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
  have hsum : (∑ i, |d i| ^ q) = ∑ i, |x i| ^ p := Finset.sum_congr rfl (fun i _ => he i)
  let S := ∑ i, |x i| ^ p
  have hS : 0 ≤ S := by unfold S; positivity
  have hsumexp : 1 / p + 1 / q = 1 := by
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  rw [lpNorm_dot_self hp.le, lpNorm_rpow (by linarith : 0 < p)]
  calc
    _ ≤ lpNorm p y * (∑ i, |d i| ^ q) ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq Finset.univ y d hpq
    _ ≤ lpNorm p x * (∑ i, |d i| ^ q) ^ (1 / q) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = S := by
      rw [hsum]
      change S ^ (1 / p) * S ^ (1 / q) = S
      rw [← Real.rpow_add' hS (by linarith : 1 / p + 1 / q ≠ 0), hsumexp, Real.rpow_one]

theorem lpNorm_neg (p : ℝ) (x : V) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

theorem lpNorm_abs (p : ℝ) (x : V) : lpNorm p |x| = lpNorm p x := by
  simp [lpNorm]

theorem lpNorm_single {p : ℝ} (hp : 2 ≤ p) (i : Fin 3) (a : ℝ) :
    lpNorm p (Pi.single i a) = |a| := by
  have hp0 : 0 < p := by linarith
  unfold lpNorm
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_div, Real.rpow_rpow_inv (abs_nonneg _) hp0.ne']
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, abs_zero, Real.zero_rpow hp0.ne']
  · simp

theorem lpNorm_two_eq (x : V) : lpNorm 2 x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  simp only [lpNorm, Real.rpow_two, Real.norm_eq_abs]

theorem continuous_lpNorm {p : ℝ} (hp : 2 ≤ p) : Continuous (lpNorm p) := by
  have hp0 : 0 < p := by linarith
  unfold lpNorm
  exact (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).comp
    (continuous_finsetSum _ (fun i _ =>
      (Real.continuous_rpow_const hp0.le).comp (continuous_apply i).abs))

theorem lpNorm_factor_mono {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / q) := by
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sub_le_sub_left (one_div_le_one_div_of_le (by linarith : 0 < p) hpq) _)

theorem lpNorm_factor_ge_one {p : ℝ} (hp : 2 ≤ p) :
    1 ≤ (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
  simpa using lpNorm_factor_mono (le_refl 2) hp

end BL.R7
