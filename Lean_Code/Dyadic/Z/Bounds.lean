import Lean_Code.Dyadic.Z.Regular
import Lean_Code.Dyadic.Z.Paths
import Lean_Code.Dyadic.Z.Tests

/-! # Control of global powers and dyadic means in the second lattice -/

open Filter Topology MeasureTheory Finset
open scoped BL ENNReal Classical
noncomputable section
namespace BL.Q6
open Q8 Stage Spec

theorem group_total (x : Z) (k : ℕ) :
    ∑ i ∈ cells (levels k), x.b i ^ 2 ≤ 2 * ‖x‖^2 := by
  refine (W_group _ (width k) (fun _ hi => levels_group (mem_cells.mp hi)) _).trans ?_
  rw [← test_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (test_nonneg ..) (x.test_le _) 2)
    (by norm_num)

theorem power_bound (x : Z) (k : ℕ) {n : ℕ} (hn : n ≤ Stage.first k) :
    mesh k ^ 2 * levelEnergy (power k) x.val n ≤ 2 * ‖x‖^2 := by
  refine le_trans ?_ (group_total x k)
  rw [cells_sum]
  calc
    _ = ∑ _ ∈ levels k, factor k (mesh k) ^ 2 * levelEnergy (power k) x.val n := by
      rw [sum_const, levels_card, nsmul_eq_mul, ← mul_assoc, factor_sq]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      refine le_trans (mul_le_mul_of_nonneg_left
        (levelEnergy_mono (power_ge _) (power_le _) (has_power k x)
          (hn.trans (mem_Ico.mp hj).1)) (sq_nonneg _)) ?_
      rw [levelEnergy, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [b_eq x ⟨j,i⟩ k hj,mul_pow]

theorem power_sqrt (x : Z) (k : ℕ) {n : ℕ} (hn : n ≤ Stage.first k) :
    Real.sqrt (levelEnergy (power k) x.val n) ≤ 2 * ‖x‖ / mesh k := by
  rw [Real.sqrt_le_left (div_nonneg (by positivity) (mesh_pos _).le), div_pow,
    le_div_iff₀ (pow_pos (mesh_pos _) _), mul_comm]
  exact (power_bound x k hn).trans (by nlinarith [sq_nonneg ‖x‖])

theorem global (k : ℕ) (x : Z) : HasPower (power k) x.val ∧
    (∫ t, ‖x.val t‖ ^ power k ∂μI) ≤ (2 * ‖x‖ / mesh k) ^ power k :=
  ⟨has_power k x, (global_power k (has_power k x)).trans
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) (power_sqrt x k (Nat.zero_le _)) (power_pos _).le)⟩

theorem terminal (x : Z) (k : ℕ) :
    Real.sqrt (energy x.val (stop k)) ≤ 2 * ‖x‖ / mesh (k+1) := by
  refine le_trans (Real.sqrt_le_sqrt ?_) (power_sqrt x (k+1) (ordered (Nat.lt_succ_self _)))
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (mass_nonneg ..)
    (mass_le_local _ _ (has_power _ x)) _


theorem regular : design.Regular := by
  apply z_regular global
  intro c
  by_cases hc : c = root
  · subst c
    exact ⟨0,0,le_rfl,fun x => Or.inr (b_root x)⟩
  by_cases he : ∃ k, level c ∈ levels k
  · obtain ⟨k,hk⟩ := he
    refine ⟨k,weightAt k c,(weightAt_pos ..).le,fun x => Or.inl ?_⟩
    rw [b_eq x c k hk,localMass_eq (power_pos k) (has_power k x),← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (weightAt_pos _ _).le
    have hh := eLpNorm_mono_measure (⇑x.val) (p := ENNReal.ofReal (power k))
      (show μI.restrict (region c) ≤ μI from Measure.restrict_le_self)
    refine le_trans (ENNReal.toReal_mono (has_power k x).2.ne hh) ?_
    have hn : 0 ≤ ∫ t, ‖x.val t‖ ^ power k ∂μI := integral_nonneg fun _ => by positivity
    rw [(has_power k x).eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr (power_pos k)).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (power_pos k).le, ENNReal.toReal_ofReal (by positivity),one_div]
  · refine ⟨0,0,le_rfl,fun x => Or.inl ?_⟩
    rw [zero_mul]
    exact (by_contra fun hx => he ((b_active x c (ne_of_gt (not_le.mp hx))).resolve_left hc))

theorem tail : UniformTail (oneVector square) (Space.φ design) := z_tail square global

end BL.Q6

