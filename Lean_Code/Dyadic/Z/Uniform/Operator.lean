import Lean_Code.Dyadic.Splitting.Cells
import Lean_Code.Dyadic.Z.Uniform.Test
import Lean_Code.Dyadic.Z.Moments

/-! # The stage expectations and the active-cell estimates -/

open Finset MeasureTheory
open scoped BL
noncomputable section
namespace BL.Q6.Uniform
open Q8 Q8.Stage Q8.Spec Q8.Spec.Space

variable {P : Spec} (h : P.SquareBound)

def E (m : ℕ) : P.Space →L[ℝ] P.Space :=
  ∑ i : Node (stop m), (Splitting.sample P (stop m) i).smulRight (Splitting.cell h (stop m) i)

theorem E_val (m : ℕ) (x : P.Space) : (E h m x).val = dyadic (stop m) x.val := by
  simp only [E, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, val_sum, val_smul,
    Splitting.cell_val]
  exact (dyadicLp_sum 1 (stop m) x.val).symm

def T (s : Finset ℕ) (d : ℕ → ℝ) (x : P.Space) : P.Space :=
  ∑ i ∈ s, d i • E h i x

theorem T_val (s : Finset ℕ) (d : ℕ → ℝ) (x : P.Space) :
    (T h s d x).val = ∑ i ∈ s, d i • dyadic (stop i) x.val := by
  simp only [T,val_sum,val_smul,E_val]

theorem T_split (s : Finset ℕ) (d : ℕ → ℝ) (x : P.Space) (k : ℕ) :
    T h s d x =
      T h (s.filter (· < k)) d x + T h (s.filter (k ≤ ·)) d x := by
  unfold T
  simpa only [not_lt] using (sum_filter_add_sum_filter_not s (· < k)
    (fun i => d i • E h i x)).symm

theorem active (s : Finset ℕ) (d : ℕ → ℝ) (x : P.Space)
    (hb : ∀ (x : P.Space) (c : Cell) (k : ℕ), level c ∈ levels k →
      x.b c = factor k (mesh k) * localMass (power k) c x.val)
    (k n : ℕ) (hn : n ∈ levels k)
    (hlate : ∀ i : Node n, localMass (power k) ⟨n,i⟩
      (∑ j ∈ s with k ≤ j, d j • dyadic (stop j) x.val) ≤
      100 * localMass (power k) ⟨n,i⟩ x.val)
    (hearly : levelEnergy (power k) (∑ i ∈ s with i < k, d i • dyadic (stop i) x.val) n ≤
      (2 * ‖x‖ * (∑ m ∈ s with m < k, |d m| / mesh (m+1))) ^ 2) :
    ∑ i : Node n, excess x (T h s d x) ⟨n,i⟩ ^ 2 ≤
      factor k (mesh k) ^ 2 * (2 * ‖x‖ * (∑ m ∈ s with m < k, |d m| / mesh (m+1))) ^ 2 := by
  let u := T h (s.filter (· < k)) d x
  let v := T h (s.filter (k ≤ ·)) d x
  have hv (i : Node n) : v.b ⟨n,i⟩ ≤ 100 * x.b ⟨n,i⟩ := by
    rw [hb _ _ k hn, hb _ _ k hn, mul_left_comm (100:ℝ), show v.val = _ from T_val h _ d x]
    exact mul_le_mul_of_nonneg_left (hlate i) (factor_nn _ (mesh_pos _).le)
  have he (i : Node n) : excess x (T h s d x) ⟨n,i⟩ ≤ u.b ⟨n,i⟩ := by
    apply max_le _ (u.b_nn _)
    apply sub_le_iff_le_add.mpr
    rw [T_split h s d x k]
    exact (u.b_add v _).trans (add_le_add le_rfl (hv i))
  refine le_trans (sum_le_sum (fun i _ => pow_le_pow_left₀ (excess_nn ..) (he i) 2)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hearly (sq_nonneg _))
  rw [levelEnergy, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [hb u _ k hn, show u.val = _ from T_val h _ d x, mul_pow]


theorem root_input (x : P.Space)
    (hx : (∫ t, ‖x.val t‖ ^ (power 0) ∂μI) ≤ (2 * ‖x‖ / mesh 0) ^ (power 0)) :
    localMass (power 0) root x.val ≤ 2 * ‖x‖ := by
  have hn : 0 ≤ ∫ t, ‖x.val t‖ ^ power 0 ∂μI := integral_nonneg fun _ => by positivity
  have hu := Real.rpow_le_rpow hn hx (inv_pos.mpr (power_pos 0)).le
  rw [Real.rpow_rpow_inv (div_nonneg (by positivity) (mesh_pos 0).le) (power_pos 0).ne'] at hu
  simpa [localMass,root,mesh,one_div] using hu

theorem root_bound (s : Finset ℕ) (d : ℕ → ℝ) (x : P.Space)
    (hroot : ∀ x : P.Space, x.b root = ‖x.val‖)
    (hp : ∀ x : P.Space, HasPower (power 0) x.val ∧
      (∫ t, ‖x.val t‖ ^ (power 0) ∂μI) ≤ (2 * ‖x‖ / mesh 0) ^ (power 0))
    (hlate : localMass (power 0) root (∑ i ∈ s with 0 ≤ i, d i • dyadic (stop i) x.val) ≤
      100 * localMass (power 0) root x.val) :
    (T h s d x).b root ≤ 200 * ‖x‖ := by
  rw [hroot, ← mass_root _ 0]
  refine (mass_le_local 0 root (hp _).1).trans ?_
  rw [T_val]
  rw [filter_true_of_mem (fun _ _ => Nat.zero_le _)] at hlate
  exact hlate.trans ((mul_le_mul_of_nonneg_left (root_input x (hp x).2)
    (by norm_num : (0:ℝ) ≤ 100)).trans_eq (by ring))

end BL.Q6.Uniform
end
