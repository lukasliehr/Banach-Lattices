import Lean_Code.AM.Factor

/-! # Supremum norm of the finite sampling map -/

open Finset
noncomputable section
namespace BL.Q1.Upper
open Model

def scale (N : ℕ) := Real.sqrt (Fintype.card (Ω N))
def cost (N : ℕ) := Real.sqrt (2 * ((N : ℝ) + 1))

lemma scale_nn (N) : 0 ≤ scale N := Real.sqrt_nonneg _
lemma cost_nn (N) : 0 ≤ cost N := Real.sqrt_nonneg _

variable {N : ℕ}

/-- The normalized pair has constant squared length two. Summing over
the sample space identifies the common value without counting vertices. -/
theorem point_norm (w : Ω N) :
    scale N ^ 2 * ((base N 0 w)^2 + (base N 1 w)^2) = 2 := by
  have he (v : Ω N) :
      (base N 0 v)^2 + (base N 1 v)^2 = (‖raw N 0‖⁻¹)^2 := by
    change (‖raw N 0‖⁻¹ * vertex v.2 0)^2 + (‖raw N 0‖⁻¹ * vertex v.2 1)^2 = _
    have hv : vertex v.2 0 ^ 2 + vertex v.2 1 ^ 2 = 1 := Q5.u_sq _
    rw [mul_pow,mul_pow,← mul_add,hv,mul_one]
  have hs (i : Fin 2) : ∑ v : Ω N, base N i v ^ 2 = 1 := by
    have hu := EuclideanSpace.norm_sq_eq (base N i)
    simpa only [base_norm,one_pow,Real.norm_eq_abs,sq_abs] using hu.symm
  have h := congrArg₂ (· + ·) (hs 0) (hs 1)
  rw [← sum_add_distrib] at h
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at h
  rw [scale,Real.sq_sqrt (Nat.cast_nonneg _),he,h]
  norm_num

private lemma plane (w : Ω N) (a b M : ℝ) (hm : 0 ≤ M)
    (ha : a^2 ≤ M^2) (hb : b^2 ≤ N * M^2) :
    |scale N * (a * base N 0 w + b * base N 1 w)| ≤ cost N * M := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (cost_nn N) hm)).mp
  have hu : (a * base N 0 w + b * base N 1 w)^2 ≤
      ((base N 0 w)^2 + (base N 1 w)^2) * (a^2 + b^2) := by
    nlinarith only [sq_nonneg (a * base N 1 w - b * base N 0 w)]
  rw [sq_abs,mul_pow,cost,mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [← mul_assoc,point_norm]
  linarith only [ha,hb]


private def sign (w : Ω N) (k : Fin N) : ℝ := if w.1 k then 1 else -1

private lemma basis_apply (w : Ω N) (k : Fin N) :
    basis (some k) w = sign w k * base N 1 w := by
  change (if w.1 k then base N 1 w else -base N 1 w) = _
  unfold sign
  split <;> simp

private lemma signed_sq (w : Ω N) (k : Fin N) (z : V N) :
    (z (some (k,1)) * sign w k)^2 ≤ ‖z‖^2 := by
  rw [mul_pow,show sign w k ^ 2 = 1 by unfold sign; split <;> norm_num,mul_one]
  exact coord_sq_le _ _

private lemma first_sq (hN : 0 < N) (w : Ω N) (z : V N) :
    (β N * ∑ k, z (some (k,1)) * sign w k)^2 ≤ N * ‖z‖^2 := by
  have hh (k : Fin N) (_ : k ∈ univ) := signed_sq w k z
  have hu := sum_le_sum hh
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)).trans ?_
  rw [← mul_assoc,card_univ,Fintype.card_fin,β,inv_pow,Real.sq_sqrt (Nat.cast_nonneg N),
    inv_mul_cancel₀ (by positivity),one_mul]
  exact hu

private lemma first (w : Ω N) (z : V N) :
    J z none w = z none * base N 0 w +
      (β N * ∑ k, z (some (k,1)) * sign w k) * base N 1 w := by
  rw [J_none]
  let L : Hilbert N →ₗ[ℝ] ℝ := {
    toFun := fun x => x w
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change z none * base N 0 w + β N * L (∑ k, z (some (k,1)) • basis (some k)) = _
  rw [map_sum,mul_assoc (β N),sum_mul]
  congr 2
  exact sum_congr rfl fun k _ => by
    change z (some (k,1)) * basis (some k) w = _
    rw [basis_apply,mul_assoc]

/-- Every sample, including the distinguished component, respects the
required upper bound. -/
theorem point_bound (hN : 0 < N) (z : V N) (i : Option (Fin N)) (w : Ω N) :
    |scale N * J z i w| ≤ cost N * ‖z‖ := by
  cases i with
  | none =>
    rw [first]
    exact plane w _ _ _ (norm_nonneg _) (coord_sq_le _ _) (first_sq hN w z)
  | some k =>
    rw [J_some]
    change |scale N * (z (some (k,0)) * base N 0 w + z (some (k,1)) * basis (some k) w)| ≤ _
    rw [basis_apply,← mul_assoc (z (some (k,1)))]
    exact plane w _ _ _ (norm_nonneg _) (coord_sq_le _ _)
      ((signed_sq w k z).trans (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hN)))


lemma sample_bound (y : F N) (i : Option (Fin N)) (w : Ω N) :
    |scale N * y i w| ≤ scale N * ‖y‖ := by
  rw [abs_mul, abs_of_nonneg (scale_nn _), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (y i) w).trans (norm_le_pi_norm y i))
    (scale_nn _)

/-- The scaled supremum dominates the Hilbert norm in every component. -/
lemma lower (y : F N) (r : ℝ) (hr : 0 ≤ r)
    (hu : ∀ i w, |scale N * y i w| ≤ r) : ‖y‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  have hc : 0 < (Fintype.card (Ω N) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  apply le_of_mul_le_mul_left _ hc
  rw [EuclideanSpace.norm_sq_eq,mul_sum]
  have h (w : Ω N) (_ : w ∈ univ) :
      (Fintype.card (Ω N) : ℝ) * ‖y i w‖^2 ≤ r^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hu i w) 2
    rw [sq_abs,mul_pow,scale,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    rwa [Real.norm_eq_abs,sq_abs]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

end BL.Q1.Upper
end
