import Lean_Code.Attainment.Space
import Lean_Code.Attainment.Defs

/-!
# Lattice norms on the rotating sequence space

Rotate only the finite prefix. In the new coordinates the prefix uses its
original exponents, while the entire remaining tail uses the Euclidean
norm. The inverse contraction and the dimension factor on the tail give
the required distortion bound.
-/

open Filter Topology
open scoped OnePoint

noncomputable section

namespace BL.R7.Frames

local notation "K" => OnePoint ℕ
local notation "V" => Fin 3 → ℝ
local notation "Rot" => (V ≃ₗ[ℝ] V)

private def tailPower (N : ℕ) : K → ℝ :=
  OnePoint.rec 2 (fun n => if n < N then exponent n else 2)

private theorem tailPower_ge (N : ℕ) (i : K) : 2 ≤ tailPower N i := by
  induction i using OnePoint.rec with
  | infty => exact le_rfl
  | coe n =>
    change 2 ≤ if n < N then exponent n else 2
    split
    · exact (exponent_gt n).le
    · exact le_rfl

/-- The target norm uses the coordinate order at every index. -/
private def tailProfile (N : ℕ) : Profile :=
  profileOf (tailPower N) (tailPower_ge N) (fun _ => LinearEquiv.refl ℝ _) (fun _ _ => rfl)

private theorem tailSolid (N : ℕ) : HasSolidNorm (Weighted (tailProfile N)) :=
  Weighted.solid fun i _ _ h => lpNorm_mono (tailPower_ge N i) h

private def prefixAction (N : ℕ) (U : ℕ → Rot) : K → Rot :=
  OnePoint.rec (LinearEquiv.refl ℝ _)
    (fun n => if n < N then U n else LinearEquiv.refl ℝ _)

/-- Finite changes of the coordinates preserve the limit at infinity. -/
private def act (N : ℕ) (U : ℕ → Rot) (x : C(K, V)) : C(K, V) where
  toFun i := prefixAction N U i (x i)
  continuous_toFun := by
    refine (OnePoint.continuous_iff_from_nat _).mpr ?_
    have h := (OnePoint.continuous_iff_from_nat x).mp x.continuous
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    change x n = (if n < N then U n else LinearEquiv.refl ℝ _) (x n)
    rw [if_neg (not_lt.mpr hn)]
    rfl

private theorem prefix_symm (N : ℕ) (U : ℕ → Rot) (i : K) :
    prefixAction N (fun n => (U n).symm) i = (prefixAction N U i).symm := by
  induction i using OnePoint.rec with
  | infty => rfl
  | coe n =>
    change (if n < N then (U n).symm else LinearEquiv.refl ℝ _) =
      (if n < N then U n else LinearEquiv.refl ℝ _).symm
    split <;> rfl

private def prefixEquiv (N : ℕ) (U : ℕ → Rot) : C(K, V) ≃ₗ[ℝ] C(K, V) where
  toFun := act N U
  invFun := act N (fun n => (U n).symm)
  left_inv x := by
    refine ContinuousMap.ext fun i => ?_
    change prefixAction N (fun n => (U n).symm) i (prefixAction N U i (x i)) = x i
    rw [prefix_symm, LinearEquiv.symm_apply_apply]
  right_inv x := by
    refine ContinuousMap.ext fun i => ?_
    change prefixAction N U i (prefixAction N (fun n => (U n).symm) i (x i)) = x i
    rw [prefix_symm, LinearEquiv.apply_symm_apply]
  map_add' x y := ContinuousMap.ext fun i => map_add (prefixAction N U i) (x i) (y i)
  map_smul' c x := ContinuousMap.ext fun i => map_smul (prefixAction N U i) c (x i)

private def approximation (F : Frames) (N : ℕ) :
    F.Space ≃ₗ[ℝ] Weighted (tailProfile N) :=
  ((Weighted.forget _).trans (prefixEquiv N F.U)).trans (Weighted.forget _).symm

/-- Before the cutoff the two fiber norms agree exactly. Beyond it,
orthogonality removes the frame from the Euclidean norm. -/
private theorem fiberBounds (F : Frames) (N : ℕ) {D : ℝ} (hD : 1 ≤ D)
    (hN : ∀ n ≥ N, (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / exponent n) ≤ D)
    (i : K) (x : V) :
    F.profile.size i x ≤ (tailProfile N).size i (prefixAction N F.U i x) ∧
    (tailProfile N).size i (prefixAction N F.U i x) ≤ D * F.profile.size i x := by
  have trivialBound (p : ℝ) (v : V) :
      lpNorm p v ≤ lpNorm p v ∧ lpNorm p v ≤ D * lpNorm p v :=
    ⟨le_rfl, le_mul_of_one_le_left (lpNorm_nonneg _ _) hD⟩
  induction i using OnePoint.rec with
  | infty => exact trivialBound 2 x
  | coe n =>
    change lpNorm (exponent n) (F.U n x) ≤
        lpNorm (if n < N then exponent n else 2)
          ((if n < N then F.U n else LinearEquiv.refl ℝ _) x) ∧
      lpNorm (if n < N then exponent n else 2)
          ((if n < N then F.U n else LinearEquiv.refl ℝ _) x) ≤
        D * lpNorm (exponent n) (F.U n x)
    by_cases hn : n < N
    · simp only [if_pos hn]
      exact trivialBound _ _
    · simp only [if_neg hn, LinearEquiv.refl_apply]
      rw [← two_iso (F.U n) (F.ortho n) x]
      refine ⟨lpNorm_le_two (exponent_gt n).le _, ?_⟩
      exact (lpNorm_two_le_factor (exponent_gt n).le _).trans
        (mul_le_mul_of_nonneg_right (hN n (le_of_not_gt hn)) (lpNorm_nonneg _ _))

private theorem normBounds (F : Frames) (N : ℕ) {D : ℝ} (hD : 1 ≤ D)
    (hN : ∀ n ≥ N, (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / exponent n) ≤ D)
    (x : F.Space) :
    ‖x‖ ≤ ‖F.approximation N x‖ ∧ ‖F.approximation N x‖ ≤ D * ‖x‖ := by
  have h (i : K) := F.fiberBounds N hD hN i (Weighted.forget _ x i)
  constructor
  · exact Weighted.norm_le fun i =>
      (h i).1.trans (Weighted.bound (F.approximation N x) i)
  · exact Weighted.norm_le fun i =>
      (h i).2.trans (mul_le_mul_of_nonneg_left (Weighted.bound x i) (zero_le_one.trans hD))

/-- The rotating sequence space has Banach lattice models of distortion
arbitrarily close to one. -/
theorem tail (F : Frames) : Almost F.Space := by
  intro ε hε
  have hD : 1 < 1 + ε := lt_add_of_pos_right _ hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((lpNorm_factor_tendsto.comp exponent_limit).eventually_le_const hD)
  let e := F.approximation N
  have hu (x : F.Space) : ‖e x‖ ≤ (1 + ε) * ‖x‖ := (F.normBounds N hD.le hN x).2
  have hl (y : Weighted (tailProfile N)) : ‖e.symm y‖ ≤ 1 * ‖y‖ := by
    rw [one_mul]
    exact (F.normBounds N hD.le hN (e.symm y)).1.trans_eq (congrArg norm (e.apply_symm_apply y))
  let T := e.toContinuousLinearEquivOfBounds (1 + ε) 1 hu hl
  refine ⟨Weighted (tailProfile N), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, tailSolid N, T, ?_⟩
  have hT : ‖T.toContinuousLinearMap‖ ≤ 1 + ε :=
    T.toContinuousLinearMap.opNorm_le_bound (zero_le_one.trans hD.le) hu
  have hT' : ‖T.symm.toContinuousLinearMap‖ ≤ 1 :=
    T.symm.toContinuousLinearMap.opNorm_le_bound zero_le_one hl
  exact (mul_le_of_le_one_right (norm_nonneg _) hT').trans hT

end BL.R7.Frames
