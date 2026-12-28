import Lean_Code.Approximation.Codes
import Lean_Code.Approximation.Product.Defs

/-! # Growth of the binary levels and decay of the multiplier error -/

namespace BL.A1
open Filter Topology
noncomputable section

theorem d_real_pos (n : ℕ) : 0 < (d n : ℝ) := by
  exact_mod_cast (Binary.dimension n).2

theorem card_H_pos (n : ℕ) : 0 < (Fintype.card (H n) : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := H n))

theorem card_H_succ (n : ℕ) :
    (Fintype.card (H (n+1)) : ℝ) = (Fintype.card (H n) : ℝ) ^ 2 := by
  have he : d (n+1) / 16 = d n / 16 + d n / 16 := by
    have := (Binary.dimension n).1
    rw [d_succ]
    omega
  rw [Binary.card_bits, Binary.card_bits, he, pow_add, Nat.cast_mul, sq]

theorem d_atTop : Tendsto (fun n => (d n : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_iff.mpr
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  have := Binary.dimension_large n
  change n ≤ d n
  omega

theorem card_H_atTop : Tendsto (fun n => (Fintype.card (H n) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_iff.mpr
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  change n ≤ Fintype.card (H n)
  rw [Binary.card_bits]
  exact (le_trans (Nat.le_add_left _ _) (Binary.dimension_large n)).trans
    (Nat.lt_two_pow_self.le)

theorem card_prefix_atTop_nat : Tendsto (fun n => Fintype.card (Prefix n)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  have hs : Function.Surjective (last (n := n)) := by
    intro x
    exact ⟨Pi.single (Fin.last n) x,
      Pi.single_eq_same (M := fun i : Fin (n+1) => G i.val) (Fin.last n) x⟩
  apply le_trans _ (Fintype.card_le_of_surjective _ hs)
  rw [Binary.card_bits]
  apply le_trans _ Nat.lt_two_pow_self.le
  change n ≤ d n / 2
  have := Binary.dimension_large n
  omega

theorem card_prefix_atTop :
    Tendsto (fun n => (Fintype.card (Prefix n) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_iff.mpr card_prefix_atTop_nat

/-- The diagonal cost series converges geometrically. -/
theorem summable_d : Summable (fun n : ℕ => (d (n+1) : ℝ) ^ (-(1/2 : ℝ))) := by
  have hs : Summable (fun n : ℕ => ((2 : ℝ) ^ (-(1/2 : ℝ))) ^ n) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  apply ((summable_nat_add_iff 11).mpr hs).congr
  intro n
  rw [d, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), show 10 + (n+1) = n+11 by omega,
    mul_comm]

theorem summable_inv_sqrt_d :
    Summable (fun n : ℕ => (Real.sqrt (d (n+1)))⁻¹) := by
  apply summable_d.congr
  intro n
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (d_real_pos _).le]

private lemma error_eq (p x : ℝ) (hx : 0 < x) :
    Real.sqrt x * (2 * x) ^ (1 / p) * (64 / x) =
      (64 * (2 : ℝ) ^ (1 / p)) * x ^ (-(1/2 - 1/p)) := by
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx.le,
    show -(1/2 - 1/p) = (1/2 + 1/p) - 1 by ring, Real.rpow_sub_one hx.ne',
    Real.rpow_add hx]
  ring

/-- The error in the first levels vanishes for every exponent above two. -/
theorem error_tendsto (p : ℝ) (hp : 2 < p) :
    Tendsto (fun n : ℕ => Real.sqrt (d (n+1)) * (2 * (d (n+1) : ℝ)) ^ (1/p) *
      (64 / (d (n+1) : ℝ))) atTop (𝓝 0) := by
  have h : 0 < 1 / 2 - 1 / p := sub_pos.mpr
    (one_div_lt_one_div_of_lt (by norm_num) hp)
  have ht := ((tendsto_rpow_neg_atTop h).comp
    (d_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (64 * (2 : ℝ) ^ (1/p))
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (error_eq p _ (d_real_pos _)).symm)

end
end BL.A1
