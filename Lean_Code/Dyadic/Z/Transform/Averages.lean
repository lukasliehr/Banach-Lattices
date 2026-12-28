import Lean_Code.Dyadic.Z.Defs
import Lean_Code.Dyadic.Transform

/-!
# Finite means lifted to L²

Dyadic means of an integrable function belong to every Lp. A single
level of the normalized integrals is particularly simple for a function
already constant there. Its value agrees with the L² square exactly.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q6
open Q8 Q8.Stage

theorem dyadic_hasPower (p : ℝ) (n : ℕ) (x : IntegrableSpace) :
    HasPower p (dyadic n x) := by
  let a := fun i : Node n => cellAverage ⟨n,i⟩ x
  apply MemLp.of_bound (Lp.memLp (dyadic n x)).aestronglyMeasurable ‖a‖
  filter_upwards [dyadic_ae n x] with t ht
  rw [ht]
  exact norm_le_pi_norm a (address n t)

namespace Sparse

/-- This is the finite mean of x lifted to L². -/
def liftMean (n : ℕ) (x : IntegrableSpace) : SquareSpace :=
  tableLp 2 n (fun i => cellAverage ⟨n,i⟩ x)

theorem liftMean_ae (n : ℕ) (x : IntegrableSpace) :
    ⇑(liftMean n x) =ᵐ[μI] ⇑(dyadic n x) :=
  (tableLp_ae 2 n (fun i => cellAverage ⟨n,i⟩ x)).trans (dyadic_ae n x).symm

theorem liftMean_toOne (n : ℕ) (x : IntegrableSpace) :
    toOne 2 (liftMean n x) = dyadic n x :=
  Lp.ext ((toOne_ae _ _).trans (liftMean_ae n x))

private theorem fixed_cell (n : ℕ) (i : Node n) {x : IntegrableSpace}
    (hx : dyadic n x = x) :
    ⇑x =ᵐ[μI.restrict (region ⟨n,i⟩)] fun _ => cellAverage ⟨n,i⟩ x := by
  have h := dyadicLp_cell 1 n x i
  rw [show dyadicLp 1 n x = x from hx] at h
  exact h

private theorem fixed_power (p : ℝ) (n : ℕ) (i : Node n) {x : IntegrableSpace}
    (hx : dyadic n x = x) :
    (∫ t in region ⟨n,i⟩, ‖x t‖^p ∂μI) = mesh n * ‖cellAverage ⟨n,i⟩ x‖^p := by
  have he : (fun t => ‖x t‖^p) =ᵐ[μI.restrict (region ⟨n,i⟩)]
      (fun _ => ‖cellAverage ⟨n,i⟩ x‖^p) := by
    filter_upwards [fixed_cell n i hx] with t ht
    rw [ht]
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul]
  exact congrArg (· * _) (region_mass ⟨n,i⟩)

theorem fixed_mass (p : ℝ) (hp : 0 < p) (n : ℕ) (i : Node n) {x : IntegrableSpace}
    (hx : dyadic n x = x) :
    localMass p ⟨n,i⟩ x = Real.sqrt (mesh n) * ‖cellAverage ⟨n,i⟩ x‖ := by
  unfold localMass
  simp only [fixed_power p n i hx, mul_div_cancel_left₀ _ (mesh_pos n).ne',
    one_div, Real.rpow_rpow_inv (norm_nonneg _) hp.ne']

theorem fixed_level (p : ℝ) (hp : 0 < p) (n : ℕ) (x : SquareSpace)
    (hx : dyadic n (toOne 2 x) = toOne 2 x) :
    levelEnergy p (toOne 2 x) n = ‖x‖^2 := by
  rw [← energy_L2 x n]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := (toOne_ae 2 x).symm.restrict.trans (fixed_cell n i hx)
  rw [fixed_mass p hp n i hx, mul_pow, Real.sq_sqrt (mesh_pos n).le]
  have h : (fun t => ‖x t‖^2) =ᵐ[μI.restrict (region ⟨n,i⟩)]
      (fun _ => ‖cellAverage ⟨n,i⟩ (toOne 2 x)‖^2) := by
    filter_upwards [he] with t ht
    rw [ht]
  rw [integral_congr_ae h, setIntegral_const, smul_eq_mul, region_mass]
  rfl

theorem liftMean_norm_le (n : ℕ) (x : IntegrableSpace) :
    ‖liftMean n x‖ ≤ Real.sqrt (energy x n) := by
  apply Real.le_sqrt_of_sq_le
  rw [← energy_L2 _ n]
  refine Finset.sum_le_sum (fun i _ => ?_)
  let c : Cell := ⟨n,i⟩
  have he := (liftMean_ae n x).restrict.trans (dyadicLp_cell 1 n x i)
  have he' : (fun t => ‖liftMean n x t‖^2) =ᵐ[μI.restrict (region ⟨n,i⟩)]
      (fun _ => ‖cellAverage ⟨n,i⟩ x‖^2) := by
    filter_upwards [he] with t ht
    rw [ht]
  rw [integral_congr_ae he', setIntegral_const, smul_eq_mul, region_mass]
  have hv : volume.real (region c) = mesh c.1 := region_mass c
  have hu := norm_integral_le_integral_norm (μ := μI.restrict (region c)) (⇑x)
  have ht : ‖cellAverage c x‖ ≤ (mesh c.1)⁻¹ * ‖cut (region_measurable c) x‖ := by
    rw [cellAverage, hv, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (mesh_pos _).le),
      cut_norm_eq_integral]
    exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (mesh_pos _).le)
  change mesh c.1 * ‖cellAverage c x‖ ^ 2 ≤ mass c x ^ 2
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (mesh_pos _).le).trans_eq ?_
  rw [mass, div_pow, Real.sq_sqrt (mesh_pos _).le]
  have hm := mesh_pos c.1
  field_simp

end Sparse
end BL.Q6
