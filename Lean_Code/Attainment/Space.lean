import Lean_Code.Attainment.Weighted
import Lean_Code.Attainment.Geometry

/-! # The rotating sequence space and its approximating lattices -/

open Filter Topology
open scoped OnePoint
noncomputable section
namespace BL.R7

local notation "K" => OnePoint ℕ
local notation "V" => Fin 3 → ℝ
local notation "Rot" => (V ≃ₗ[ℝ] V)

/-- The unrotated coordinates are the values of a continuous function on K.
The norm at a finite index n is evaluated after applying the nth frame. -/
structure Frames where
  U : ℕ → Rot
  ortho : ∀ n x, U n x ⬝ᵥ U n x = x ⬝ᵥ x

def exponent (n : ℕ) : ℝ := 2 + 1 / ((n : ℝ) + 1)

theorem exponent_gt (n : ℕ) : 2 < exponent n := by
  unfold exponent
  exact lt_add_of_pos_right _ (by positivity)

theorem exponent_limit : Tendsto exponent atTop (𝓝 2) := by
  unfold exponent
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

def powerAt : K → ℝ := OnePoint.rec 2 exponent

theorem powerAt_ge (i : K) : 2 ≤ powerAt i := by
  induction i using OnePoint.rec with
  | infty => exact le_rfl
  | coe n => exact (exponent_gt n).le

theorem two_iso (r : Rot) (hr : ∀ x, r x ⬝ᵥ r x = x ⬝ᵥ x) (x : V) :
    lpNorm 2 (r x) = lpNorm 2 x := by
  have he : lpNorm 2 (r x) ^ 2 = lpNorm 2 x ^ 2 := by rw [lpNorm_two_sq, hr, lpNorm_two_sq]
  nlinarith [lpNorm_nonneg 2 (r x), lpNorm_nonneg 2 x]

def profileOf (p : K → ℝ) (hp : ∀ i, 2 ≤ p i) (U : K → Rot)
    (hU : ∀ i x, U i x ⬝ᵥ U i x = x ⬝ᵥ x) : Profile where
  size i x := lpNorm (p i) (U i x)
  low i x := calc
    ‖x‖ ≤ lpNorm 2 x := norm_le_lpNorm le_rfl _
    _ = lpNorm 2 (U i x) := (two_iso _ (hU i) _).symm
    _ ≤ 2 * ‖U i x‖ := lpNorm_two_le _
    _ ≤ 2 * lpNorm (p i) (U i x) := by gcongr; exact norm_le_lpNorm (hp i) _
  high i x := by
    refine (lpNorm_le_two (hp i) _).trans ?_
    rw [two_iso _ (hU i)]
    exact lpNorm_two_le _
  triangle i x y := by rw [map_add]; exact lpNorm_add (hp i) _ _
  hom i a x := by rw [map_smul]; exact lpNorm_smul (hp i) a _

namespace Frames

variable (F : Frames)

def rot : K → Rot := OnePoint.rec (LinearEquiv.refl ℝ _) F.U

theorem rot_ortho (i : K) (x : V) : F.rot i x ⬝ᵥ F.rot i x = x ⬝ᵥ x := by
  induction i using OnePoint.rec with
  | infty => rfl
  | coe n => exact F.ortho n x

def profile : Profile := profileOf powerAt powerAt_ge F.rot F.rot_ortho

abbrev Space := Weighted F.profile

/-- The nth coordinate after rotation. -/
def coord (n : ℕ) : F.Space →ₗ[ℝ] V :=
  (F.U n).toLinearMap.comp
    ((ContinuousMap.evalCLM ℝ (n : K)).toLinearMap.comp (Weighted.forget _).toLinearMap)

theorem coord_le (x : F.Space) (n : ℕ) : lpNorm (exponent n) (F.coord n x) ≤ ‖x‖ :=
  Weighted.bound x (n : K)

def limit : F.Space →ₗ[ℝ] V :=
  (ContinuousMap.evalCLM ℝ (∞ : K)).toLinearMap.comp (Weighted.forget _).toLinearMap

theorem convergence (x : F.Space) :
    Tendsto (fun n => (F.U n).symm (F.coord n x)) atTop (𝓝 (F.limit x)) := by
  have h := (OnePoint.continuous_iff_from_nat (Weighted.forget _ x)).mp
    (Weighted.forget _ x).continuous
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact ((F.U n).symm_apply_apply _).symm

/-- Constant in the frame that is used for convergence. -/
def unit : V →ₗ[ℝ] F.Space where
  toFun x := (Weighted.forget _).symm (ContinuousMap.const K x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem limit_unit (x : V) : F.limit (F.unit x) = x := rfl

theorem coord_unit (n : ℕ) (x : V) : F.coord n (F.unit x) = F.U n x := rfl

end Frames
end BL.R7
