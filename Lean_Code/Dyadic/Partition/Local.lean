import Lean_Code.Dyadic.Partition.Cut

/-! # Local Jensen estimates and orthogonality for dyadic averages -/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal RealInnerProductSpace
noncomputable section

namespace BL.Q8

/-- Raw integral and normalized integral as bounded linear forms. -/
def cellIntegralCLM (c : Cell) : RealLp 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ t in region c, f t
       map_add' := by
         intro f g
         refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))).trans ?_
         exact integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn
       map_smul' := by
         intro a f
         exact (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a f))).trans
           (integral_smul a (⇑f)) } : RealLp 1 →ₗ[ℝ] ℝ)
    1 (by
      intro f
      rw [one_mul, L1.norm_eq_integral_norm]
      change ‖∫ t in region c, f t‖ ≤ _
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral (L1.integrable_coeFn f).norm (Eventually.of_forall
          (fun t => norm_nonneg (f t)))))

def cellAverageCLM (c : Cell) : RealLp 1 →L[ℝ] ℝ :=
  (volume.real (region c))⁻¹ • cellIntegralCLM c

theorem cellAverageCLM_apply (c : Cell) (f : RealLp 1) :
    cellAverageCLM c f = cellAverage c f := rfl

theorem cellIntegralCLM_mono (c : Cell) : Monotone (cellIntegralCLM c) :=
  fun x y h => setIntegral_mono_ae (L1.integrable_coeFn x).integrableOn
    (L1.integrable_coeFn y).integrableOn ((Lp.coeFn_le _ _).mpr h)

theorem gridMeas_mono_region (c : Cell) {n : ℕ} (h : c.1 ≤ n) :
    MeasurableSet[gridMeas n] (region c) :=
  gridMeas_mono h _ (gridMeas_region c.1 c.2)

/-- A later expectation commutes with restriction to an earlier cell. -/
theorem dyadic_cut (c : Cell) {n : ℕ} (h : c.1 ≤ n) (f : RealLp 1) :
    dyadic n (cut (region_measurable c) f) = cut (region_measurable c) (dyadic n f) := by
  apply Lp.ext
  exact (dyadicLp_condExp 1 _ _).trans ((condExp_congr_ae (cut_ae (region_measurable c) f)).trans
    ((condExp_indicator (L1.integrable_coeFn f) (gridMeas_mono_region c h)).trans
      ((dyadicLp_condExp 1 n f).symm.indicator.trans (cut_ae (region_measurable c) _).symm)))

theorem dyadic_setIntegral (c : Cell) {n : ℕ} (h : c.1 ≤ n) (f : RealLp 1) :
    (∫ t in region c, dyadic n f t) = ∫ t in region c, f t := by
  rw [integral_congr_ae (ae_restrict_of_ae (dyadicLp_condExp 1 n f))]
  exact setIntegral_condExp (gridMeas_le n) (L1.integrable_coeFn f) (gridMeas_mono_region c h)

theorem dyadic_eLpNorm (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : RealLp 1) :
    eLpNorm (dyadic n f) p volume ≤ eLpNorm f p volume := by
  rw [eLpNorm_congr_ae (dyadicLp_condExp 1 n f)]
  exact eLpNorm_condExp_le_eLpNorm _ hp

theorem dyadic_memLp (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : RealLp 1}
    (hf : MemLp (⇑f) p volume) : MemLp (⇑(dyadic n f)) p volume :=
  (hf.condExp hp).ae_eq (dyadicLp_condExp 1 n f).symm

theorem dyadic_local_rpow (c : Cell) {n : ℕ} (h : c.1 ≤ n)
    {r : ℝ} (hr : 1 ≤ r) {f : RealLp 1}
    (hf : Integrable (fun t => |f t| ^ r) volume) :
    (∫ t in region c, |dyadic n f t| ^ r) ≤ ∫ t in region c, |f t| ^ r := by
  have he := setIntegral_norm_condExp_rpow_le (f := ⇑f) hr (gridMeas_mono_region c h)
    (by simpa only [Real.norm_eq_abs] using hf)
  simp only [Real.norm_eq_abs] at he
  refine le_trans (le_of_eq (integral_congr_ae ?_)) he
  filter_upwards [ae_restrict_of_ae (dyadicLp_condExp 1 n f)] with t ht
  rw [ht]

theorem cellAverage_rpow_le (c : Cell) {r : ℝ} (hr : 1 ≤ r) {f : I → ℝ}
    (hf : Integrable f volume) (hf' : Integrable (fun t => |f t| ^ r) volume) :
    |cellAverage c f| ^ r ≤ cellAverage c (fun t => |f t| ^ r) := by
  rcases c with ⟨n,i⟩
  have he := setIntegral_norm_condExp_rpow_le (f := f) hr (gridMeas_region n i)
    (by simpa only [Real.norm_eq_abs] using hf')
  simp only [Real.norm_eq_abs] at he
  have hc : EqOn (fun t => |volume[f | gridMeas n] t| ^ r)
      (fun _ => |cellAverage ⟨n,i⟩ f| ^ r) (region ⟨n,i⟩) := by
    intro x hx
    dsimp only
    rw [condExp_cell hf hx]
  rw [setIntegral_congr_fun (region_measurable _) hc, setIntegral_const, smul_eq_mul] at he
  exact (le_inv_mul_iff₀ (region_mass_pos _)).mpr he

/-- The dyadic expectation in real L² is self-adjoint. -/
theorem dyadic_two_inner (n : ℕ) (f g : RealLp 2) :
    ⟪dyadicLp 2 n f, g⟫ = ⟪f, dyadicLp 2 n g⟫ := by
  rw [dyadicLp_sum, dyadicLp_sum, ← real_inner_comm f, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left, cellIndicator,
    L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one, cellAverage, cellAverage]
  ring

/-- A later martingale difference is perpendicular to every earlier
step, including a conditional expectation of a different vector. -/
theorem dyadic_two_orthogonal {m n : ℕ} (h : m ≤ n) (f g : RealLp 2) :
    ⟪dyadicLp 2 m f, dyadicLp 2 (n+1) g - dyadicLp 2 n g⟫ = 0 := by
  rw [dyadic_two_inner, map_sub, dyadicLp_tower, dyadicLp_tower,
    min_eq_left (show m ≤ n+1 by omega), min_eq_left h, sub_self, inner_zero_right]

end BL.Q8
