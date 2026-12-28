import Lean_Code.Supplements.Almost.Finite
import Lean_Code.AM.Profile

/-!
# Weighted profile spaces

The space of weighted sequences is the preimage of the original closed
profile lattice under the inverse diagonal. The range of the weighted
sampling map is equipped with its subspace norm.
-/

open BoundedContinuousFunction
noncomputable section

namespace BL.Q1.Almost

open Model

variable {N : ℕ} (w : Weight) (hN : 0 < N) (P : Patterns N)

def data (hN : 0 < N) : Profile.Data N (F N) where
  J := J
  B := B
  H := LinearMap.range (profile N)
  left := left_inverse
  jBound := norm_J hN
  bBound := norm_B
  modulus := by
    rintro _ ⟨f, rfl⟩
    exact ⟨|f|, profile_abs f⟩
  forward t := ⟨lin N t, funext fun sk => profile_lin sk.1 sk.2 t⟩
  backward := by
    rintro _ ⟨f, rfl⟩
    exact ⟨coefficients f, fun sk => read_profile f sk.1 sk.2⟩

def diagonal (r : ℝ) : (ℕ →ᵇ F N) →L[ℝ] (ℕ →ᵇ F N) :=
  ContinuousLinearMap.compLeftContinuousBounded ℕ
    (LinearMap.toContinuousLinearMap (scale r : F N →ₗ[ℝ] F N))

theorem diagonal_apply (r : ℝ) (x : ℕ →ᵇ F N) (n : ℕ) :
    diagonal r x n = scale r (x n) := rfl

theorem diagonal_left (x : ℕ →ᵇ F N) : diagonal w.a⁻¹ (diagonal w.a x) = x :=
  BoundedContinuousFunction.ext fun n => inv_scale w (x n)

theorem diagonal_right (x : ℕ →ᵇ F N) : diagonal w.a (diagonal w.a⁻¹ x) = x :=
  BoundedContinuousFunction.ext fun n => scale_inv w (x n)

def space (w : Weight) (hN : 0 < N) (P : Patterns N) : Submodule ℝ (ℕ →ᵇ F N) :=
  (Profile.space P (data hN)).comap (diagonal w.a⁻¹).toLinearMap

abbrev Target := ↥(space w hN P)

theorem mem_space (x : ℕ →ᵇ F N) :
    x ∈ space w hN P ↔ diagonal w.a⁻¹ x ∈ Profile.space P (data hN) := Iff.rfl

instance complete_target : CompleteSpace (Target w hN P) :=
  IsClosed.completeSpace_coe
    (hs := (Profile.space_closed P (data hN)).preimage (diagonal w.a⁻¹).continuous)

theorem space_abs {x : ℕ →ᵇ F N} (hx : x ∈ space w hN P) : |x| ∈ space w hN P := by
  have he : diagonal w.a⁻¹ |x| = |diagonal w.a⁻¹ x| :=
    BoundedContinuousFunction.ext fun n => scale_abs _ (inv_nonneg.mpr w.pos.le) (x n)
  rw [mem_space, he]
  exact Profile.space_abs P (data hN) hx

instance lattice : Lattice (Target w hN P) := by
  refine Subtype.lattice (P := fun x => x ∈ space w hN P) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact (space w hN P).smul_mem _ ((space w hN P).add_mem ((space w hN P).add_mem hx hy)
      (space_abs w hN P ((space w hN P).sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact (space w hN P).smul_mem _ ((space w hN P).sub_mem ((space w hN P).add_mem hx hy)
      (space_abs w hN P ((space w hN P).sub_mem hy hx)))

instance ordered : IsOrderedAddMonoid (Target w hN P) where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c.val i)
  add_le_add_right _ _ h c i := add_le_add_right (h i) (c.val i)

instance positive : PosSMulMono ℝ (Target w hN P) where
  smul_le_smul_of_nonneg_left _ hr _ _ h i := smul_le_smul_of_nonneg_left (h i) hr

instance solid : HasSolidNorm (Target w hN P) where
  solid := by
    intro x y h
    change ‖x.val‖ ≤ ‖y.val‖
    exact norm_le_norm_of_abs_le_abs (show |x.val| ≤ |y.val| from h)

theorem weight_mem (x : ℕ →ᵇ F N) (hx : x ∈ Profile.space P (data hN)) :
    diagonal w.a x ∈ space w hN P := by
  rw [mem_space, diagonal_left]
  exact hx

def weight : Profile.Y P (data hN) →L[ℝ] Target w hN P :=
  ((diagonal w.a).comp (Profile.space P (data hN)).subtypeL).codRestrict (space w hN P)
    fun x => weight_mem w hN P x.val x.property

/-- The weighted forward and backward maps are conjugate to the original ones. -/
def sample : X P →L[ℝ] Target w hN P :=
  (weight w hN P).comp (Profile.embed P (data hN))

def read : Target w hN P →L[ℝ] X P :=
  (Profile.retract P (data hN)).comp
    (((diagonal w.a⁻¹).comp (space w hN P).subtypeL).codRestrict
      (Profile.space P (data hN)) fun y => y.property)

theorem sample_apply (x : X P) (n : ℕ) :
    (sample w hN P x).val n = scale w.a (J (x.val n)) := rfl

theorem read_apply (y : Target w hN P) (n : ℕ) :
    (read w hN P y).val n = B (scale w.a⁻¹ (y.val n)) := rfl

theorem read_sample (x : X P) : read w hN P (sample w hN P x) = x := by
  apply X_ext
  intro n
  rw [read_apply, sample_apply, inv_scale, left_inverse]

theorem sample_bound (x : X P) : ‖sample w hN P x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  change ‖(sample w hN P x).val‖ ≤ _
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
  rw [sample_apply]
  exact (scale_bound w _).trans ((norm_J hN _).trans
    (mul_le_mul_of_nonneg_left (apply_le_norm _ _ _) (Real.sqrt_nonneg _)))

theorem read_bound (y : Target w hN P) : ‖read w hN P y‖ ≤ w.a⁻¹ * ‖y‖ := by
  apply (norm_le_iff P _ _).mpr
  intro n
  rw [read_apply]
  exact (norm_B _).trans ((inv_bound w _).trans (mul_le_mul_of_nonneg_left
    (y.val.norm_coe_le_norm n) (inv_nonneg.mpr w.pos.le)))

theorem project_bound (y : Target w hN P) :
    ‖sample w hN P (read w hN P y)‖ ≤ (1+w.a) * ‖y‖ := by
  change ‖(sample w hN P (read w hN P y)).val‖ ≤ _
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
  rw [sample_apply, read_apply]
  refine (projection_bound w hN _).trans ?_
  rw [scale_inv]
  exact mul_le_mul_of_nonneg_left (y.val.norm_coe_le_norm n) (add_nonneg zero_le_one w.pos.le)

theorem row_upper (x : X P) (r : ℝ)
    (h : ∀ n, ‖scale w.a (J (x.val n))‖ ≤ r) : ‖sample w hN P x‖ ≤ r :=
  BoundedContinuousFunction.norm_le_of_nonempty (f := (sample w hN P x).val) |>.mpr h

theorem row_lower (x : X P) (n : ℕ) : ‖scale w.a (J (x.val n))‖ ≤ ‖sample w hN P x‖ :=
  (sample w hN P x).val.norm_coe_le_norm n

end BL.Q1.Almost
