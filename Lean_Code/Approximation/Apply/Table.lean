import Lean_Code.Approximation.Weighted.Defs
import Lean_Code.Approximation.Trace

/-!
# Weighted partition tables

The Hilbert coordinate is injective but its norm is only bounded by the
weighted norm. Pairing in that coordinate identifies all cell integral
functionals and transports linear refinement identities to the dual.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

noncomputable section

namespace BL.A1.Apply

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : Weighted μ ι)

/-- Pairing through the first L² coordinate. -/
def dual : D.X →ₗ[ℝ] (D.X →L[ℝ] ℝ) where
  toFun x := (innerSL ℝ (D.ι x)).comp D.ι
  map_add' x y := by
    ext z
    change ⟪D.ι (x+y), D.ι z⟫_ℝ = ⟪D.ι x, D.ι z⟫_ℝ + ⟪D.ι y, D.ι z⟫_ℝ
    rw [map_add, inner_add_left]
  map_smul' c x := by
    ext z
    change ⟪D.ι (c • x), D.ι z⟫_ℝ = c * ⟪D.ι x, D.ι z⟫_ℝ
    rw [map_smul, real_inner_smul_left]

theorem dual_norm (x : D.X) : ‖dual D x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  exact (norm_inner_le_norm (𝕜 := ℝ) (D.ι x) (D.ι y)).trans
    (mul_le_mul (D.norm_ι_le x) (D.norm_ι_le y) (norm_nonneg _) (norm_nonneg _))

/-- The sum of the dual vectors has the same signed-sum bound as the cells. -/
theorem dual_sum {α : Type*} [Fintype α] (u : α → D.X) (a : α → ℝ) :
    ‖∑ i, a i • dual D (u i)‖ ≤ ‖∑ i, a i • u i‖ := by
  simpa only [map_sum, map_smul] using dual_norm D (∑ i, a i • u i)

/-- The first coordinate of the weighted vector is an indicator. -/
def Represents (s : Set Ω) (x : D.X) : Prop :=
  ⇑(D.ι x) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ))

theorem Represents.unique {D : Weighted μ ι} {s : Set Ω} {x y : D.X}
    (hx : Represents D s x) (hy : Represents D s y) : x = y :=
  D.ι_injective (Lp.ext (Filter.EventuallyEq.trans hx (Filter.EventuallyEq.symm hy)))

theorem Represents.smul {D : Weighted μ ι} {s : Set Ω} {x : D.X}
    (hx : Represents D s x) (c : ℝ) :
    ⇑(D.ι (c • x)) =ᵐ[μ] s.indicator (fun _ => c) := by
  rw [map_smul]
  unfold Represents at hx
  filter_upwards [Lp.coeFn_smul c (D.ι x), hx] with ω hw hω
  by_cases h : ω ∈ s <;> simp [hw, hω, h]

/-- Multiplication of sampled coefficients by disjoint indicator vectors. -/
theorem table {α : Type*} [Fintype α] (π : Ω → α) (u : α → D.X)
    (hu : ∀ i, Represents D {ω | π ω = i} (u i)) (a : α → ℝ) :
    ⇑(D.ι (∑ i, a i • u i)) =ᵐ[μ] fun ω => a (π ω) := by
  classical
  rw [map_sum]
  have hs : ∀ᵐ ω ∂μ, ∀ i, D.ι (a i • u i) ω =
      ({t | π t = i} : Set Ω).indicator (fun _ => a i) ω :=
    eventually_all.mpr (fun i => (hu i).smul (a i))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => D.ι (a i • u i)), hs]
    with ω hsum hω
  rw [hsum, Finset.sum_apply]
  simp only [hω]
  simp [Set.indicator_apply]

theorem table_eq {α : Type*} [Fintype α] (π : Ω → α) (u : α → D.X)
    (hu : ∀ i, Represents D {ω | π ω = i} (u i)) (a : α → ℝ) (x : D.X)
    (hx : ⇑(D.ι x) =ᵐ[μ] fun ω => a (π ω)) : x = ∑ i, a i • u i :=
  D.ι_injective (Lp.ext (hx.trans (table D π u hu a).symm))

variable [IsFiniteMeasure μ]

theorem Represents.dual_apply {D : Weighted μ ι} {s : Set Ω} {v : D.X}
    (hv : Represents D s v) (hs : MeasurableSet s) (x : D.X) :
    dual D v x = ∫ ω in s, D.ι x ω ∂μ := by
  have he : D.ι v = indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) :=
    Lp.ext (Filter.EventuallyEq.trans hv indicatorConstLp_coeFn.symm)
  change ⟪D.ι v, D.ι x⟫_ℝ = _
  rw [he, L2.inner_indicatorConstLp_one]

theorem Represents.mono {D : Weighted μ ι} [PartialOrder D.X]
    (hm : Monotone D.ι) {s : Set Ω} {v : D.X} (hv : Represents D s v)
    (hs : MeasurableSet s) : Monotone (dual D v) := by
  intro x y hxy
  rw [hv.dual_apply hs, hv.dual_apply hs]
  apply setIntegral_mono_ae
  · exact ((Lp.memLp (D.ι x)).integrable (by norm_num)).integrableOn
  · exact ((Lp.memLp (D.ι y)).integrable (by norm_num)).integrableOn
  · exact (Lp.coeFn_le _ _).mpr (hm hxy)

theorem Represents.mass {D : Weighted μ ι} {s : Set Ω} {v : D.X}
    (hv : Represents D s v) (hs : MeasurableSet s) :
    dual D v v = μ.real s := by
  rw [hv.dual_apply hs]
  have he : ⇑(D.ι v) =ᵐ[μ.restrict s] (fun _ => (1 : ℝ)) := by
    unfold Represents at hv
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem hs] with ω hω hmem
    rw [hω, indicator_of_mem hmem]
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul, mul_one]

theorem Represents.off_diagonal {D : Weighted μ ι} {s t : Set Ω} {v w : D.X}
    (hv : Represents D s v) (hw : Represents D t w)
    (hs : MeasurableSet s) (hd : Disjoint t s) : dual D v w = 0 := by
  rw [hv.dual_apply hs]
  have he : ⇑(D.ι w) =ᵐ[μ.restrict s] (fun _ => (0 : ℝ)) := by
    unfold Represents at hw
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_mem hs] with ω hω hmem
    rw [hω, indicator_of_notMem (disjoint_left.mp hd.symm hmem)]
  rw [integral_congr_ae he, integral_zero]

end BL.A1.Apply
