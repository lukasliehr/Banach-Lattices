import Lean_Code.Attainment.Space

/-! # Local tests in the rotating space -/

open Filter Topology
open scoped OnePoint Classical
noncomputable section
namespace BL.R7.Frames

local notation "K" => OnePoint ℕ
local notation "V" => Fin 3 → ℝ
variable (F : Frames)

/-- A spike has the specified rotated value at one index. -/
def spike (n : ℕ) : V →ₗ[ℝ] F.Space where
  toFun x := (Weighted.forget _).symm
    ⟨fun i => if i = (n : K) then (F.U n).symm x else 0, by
      rw [OnePoint.continuous_iff_from_nat, if_neg (OnePoint.infty_ne_coe n)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop n] with m hm
      exact (if_neg (mt OnePoint.coe_eq_coe.mp hm.ne')).symm⟩
  map_add' x y := by
    apply (Weighted.forget _).injective
    ext i j
    simp only [map_add, LinearEquiv.apply_symm_apply, ContinuousMap.add_apply]
    by_cases h : i = (n : K) <;> simp [h]
  map_smul' c x := by
    apply (Weighted.forget _).injective
    ext i j
    simp only [map_smul, LinearEquiv.apply_symm_apply, ContinuousMap.smul_apply, RingHom.id_apply]
    by_cases h : i = (n : K) <;> simp [h]

@[simp] theorem coord_spike (n : ℕ) (x : V) : F.coord n (F.spike n x) = x := by
  change F.U n (if (n : K) = (n : K) then (F.U n).symm x else 0) = x
  rw [if_pos rfl, LinearEquiv.apply_symm_apply]

theorem coord_spike_other {m n : ℕ} (hmn : m ≠ n) (x : V) : F.coord m (F.spike n x) = 0 := by
  change F.U m (if (m : K) = (n : K) then (F.U n).symm x else 0) = 0
  rw [if_neg (mt OnePoint.coe_eq_coe.mp hmn), map_zero]

@[simp] theorem limit_spike (n : ℕ) (x : V) : F.limit (F.spike n x) = 0 := by
  change (if (∞ : K) = (n : K) then (F.U n).symm x else 0) = 0
  rw [if_neg (OnePoint.infty_ne_coe n)]

def away (n : ℕ) : V →ₗ[ℝ] F.Space := F.unit - (F.spike n).comp (F.U n).toLinearMap

@[simp] theorem coord_test (n : ℕ) (x t : V) :
    F.coord n (F.spike n x + F.away n t) = x := by
  simp [away, coord_unit]

theorem test_bound (n : ℕ) (x t : V) (ht : 4 * ‖t‖ < ‖x‖) :
    ‖F.spike n x + F.away n t‖ ≤ lpNorm (exponent n) x := by
  have ht' : lpNorm 2 t ≤ lpNorm (exponent n) x := by
    have := norm_le_lpNorm (exponent_gt n).le x
    linarith [lpNorm_two_le t, norm_nonneg t]
  apply Weighted.norm_le
  intro i
  induction i using OnePoint.rec with
  | infty =>
    change lpNorm 2 (F.limit (F.spike n x + F.away n t)) ≤ _
    simpa [away] using ht'
  | coe m =>
    change lpNorm (exponent m) (F.coord m (F.spike n x + F.away n t)) ≤ _
    by_cases h : m = n
    · subst m; rw [coord_test]
    · simp only [away, LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub,
        coord_spike_other F h, coord_unit, zero_add, sub_zero]
      exact (lpNorm_le_two (exponent_gt m).le _).trans ((two_iso _ (F.ortho m) t).le.trans ht')

end BL.R7.Frames

