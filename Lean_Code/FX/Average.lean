import Lean_Code.FX.Insert
import Lean_Code.FX.Dual

/-! # Removing the off-diagonal terms by finite sign averaging -/

open Filter Topology BL.Q8
noncomputable section
namespace BL.FX

namespace Signs
open Finset
variable {I : Type}

def value (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

theorem abs_value (s : I → Bool) (i : I) : |value s i| = 1 := by
  unfold value
  split <;> simp

open Classical in
def flip (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv := by intro s; ext j; by_cases h : j = i <;> simp [h]
  right_inv := by intro s; ext j; by_cases h : j = i <;> simp [h]

theorem flip_i (i : I) (s : I → Bool) : value (flip i s) i = -value s i := by
  classical
  cases h : s i <;> simp [value,flip,h]

theorem flip_ne {i j : I} (s : I → Bool) (h : j ≠ i) : value (flip i s) j = value s j := by
  classical
  simp [value,flip,h]

variable [Fintype I] [DecidableEq I]

theorem pair (i j : I) : (∑ s : I → Bool, value s i * value s j) =
    if i = j then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have H (s : I → Bool) : value s i * value s i = 1 := by
      unfold value
      split <;> simp
    simp [H]
  rw [if_neg h]
  apply eq_zero_of_neg_eq
  rw [← sum_neg_distrib]
  apply Fintype.sum_equiv (flip i)
  intro s
  rw [flip_i,flip_ne _ (Ne.symm h),neg_mul]

theorem diagonal (f : I → I → X) {b : ℝ}
    (h : ∀ d : I → ℝ, (∀ i, |d i| = 1) →
      ‖∑ i, ∑ j, (d i * d j) • f i j‖ ≤ b) : ‖∑ i, f i i‖ ≤ b := by
  let T (s : I → Bool) := ∑ i, ∑ j, (value s i * value s j) • f i j
  have he : (∑ s, T s) = (Fintype.card (I → Bool) : ℝ) • ∑ i, f i i := by
    unfold T
    rw [sum_comm,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [← sum_smul,pair,ite_smul,zero_smul]
    simp
  have hb : ‖∑ s, T s‖ ≤ (Fintype.card (I → Bool) : ℝ) * b := by
    refine (norm_sum_le ..).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun s _ => h (value s) (abs_value s))
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hb
  exact le_of_mul_le_mul_left hb (by exact_mod_cast Fintype.card_pos (α := I → Bool))

end Signs

theorem X.pull_sum {I : Type} (s : Finset I) (h : Action) (x : I → X) :
    X.pull h (∑ i ∈ s, x i) = ∑ i ∈ s, X.pull h (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,X.pull_add,ih]

namespace Rows.Space
variable {I : Type} [Fintype I] [Nonempty I] {R : Rows I}

def part (P : Bidual R.Space →L[ℝ] R.Space) (v : R.G.V) : Bidual X →L[ℝ] X :=
  (read R v).comp (P.comp (second (ins R v)))

theorem part_retr {P : Bidual R.Space →L[ℝ] R.Space} (h : Retr P) (v : R.G.V) :
    Retr (part P v) := by
  intro x
  simp only [part,ContinuousLinearMap.comp_apply,second_incl,h _,read_apply,co_ins]

theorem part_norm (P : Bidual R.Space →L[ℝ] R.Space) (v : R.G.V) : ‖part P v‖ ≤ ‖P‖ := by
  unfold part
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_read R v)).trans ?_)
  exact (P.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((second_norm _).trans (norm_ins R v)))

theorem diagonal (P : Bidual R.Space →L[ℝ] R.Space) (a : R.G.E) (z : I → Bidual X)
    (hu : ∀ d : I → ℝ, (∀ i, |d i| = 1) →
      ‖∑ i, d i • second (ins R (R.G.atV a i)) (z i)‖ ≤ 1) :
    ‖∑ i, X.pull (R.act a i) (part P (R.G.atV a i) (z i))‖ ≤ ‖P‖ := by
  classical
  let w (i) := R.G.atV a i
  let Y (j) := second (ins R (w j)) (z j)
  let f (i j : I) := X.pull (R.act a i) ((P (Y j)).co (w i))
  refine Signs.diagonal f ?_
  intro d hd
  have hh := (signed_row (P (∑ j, d j • Y j)) a d hd).trans
    ((P.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu d hd)))
  simp only [map_sum,map_smul,co_sum,co_smul,X.pull_sum,X.pull_smul,Finset.smul_sum,
    smul_smul] at hh
  exact hh

end Rows.Space
end BL.FX
