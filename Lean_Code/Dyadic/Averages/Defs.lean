import Lean_Code.Dyadic.Partition.Geometry

/-! # Successive probability vectors on the dyadic stage indices -/

open Finset
noncomputable section

namespace BL.Q6
open BL.Q8

/-- Block j contains 2^j consecutive stage indices, starting at 2^j. -/
def block (j : ℕ) := Finset.Ico (2^j) (2^(j+1))

/-- The probability weights used on this block. -/
def coeff (j _m : ℕ) : ℝ := mesh j

theorem block_card (j : ℕ) : (block j).card = 2^j := by
  rw [block,Nat.card_Ico,pow_succ]
  omega

theorem block_nonempty (j : ℕ) : (block j).Nonempty :=
  Finset.card_pos.mp (by rw [block_card]; positivity)

theorem coeff_nonneg (j m : ℕ) : 0 ≤ coeff j m := (mesh_pos j).le

theorem block_sum (j : ℕ) : ∑ m ∈ block j, coeff j m = 1 := by
  simp only [coeff,sum_const,block_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact two_pow_mul_mesh j

theorem block_order (j k : ℕ) (h : j < k) :
    ∀ m ∈ block j, ∀ n ∈ block k, m < n := by
  intro m hm n hn
  have he : (2:ℕ)^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) h
  exact (mem_Ico.mp hm).2.trans_le (he.trans (mem_Ico.mp hn).1)

theorem block_log {m j : ℕ} (hm : m ∈ block j) : Nat.log 2 m = j :=
  Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hm).1 (mem_Ico.mp hm).2

theorem block_disjoint (t : Finset ℕ) : (t : Set ℕ).PairwiseDisjoint block := by
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun _ hi hj => hij ((block_log hi).symm.trans (block_log hj))

end BL.Q6
