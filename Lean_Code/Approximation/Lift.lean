import Lean_Code.Approximation.Current
import Lean_Code.Approximation.Future
import Lean_Code.Approximation.Weighted.Estimates
import Lean_Code.Approximation.Compact

/-! # Lifting prefix operators to the weighted diagonal -/

open Filter Topology MeasureTheory
noncomputable section
namespace BL.A1.Fourier
variable (D : Weighted μ RectIndex) (C : ∀ n, Codes n)

def packTable (n : ℕ) : (Prefix n → ℝ) →ₗ[ℝ] D.X where
  toFun g := ∑ i, g i • D.indic (measurableSet_cell n i)
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, smul_smul]

theorem packTable_read (n : ℕ) (g : Prefix n → ℝ) :
    D.ι (packTable D n g) = (grid n).step g := by
  change D.ι (∑ i, g i • D.indic (measurableSet_cell n i)) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- Apply finite averaging, one multiplier in the last coordinate, then
realize the result as a weighted family. -/
def approx (n : ℕ) : D.X →ₗ[ℝ] D.X :=
  (packTable D (n+1)).comp
    ((table C n).comp ((grid (n+1)).mean.comp D.ι.toLinearMap))

theorem approx_read (n : ℕ) (x : D.X) :
    D.ι (approx D C n x) = operator C n (D.ι x) :=
  packTable_read _ _ _

theorem finite_rank (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (approx D C n)) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ (packTable D (n+1)))

def cylinders : Set D.X :=
  {x | ∃ (n : ℕ) (f : Prefix n → ℝ), ⇑(D.ι x) =ᵐ[μ] fun w => f (pref n w)}

theorem fixes_cylinders (x : D.X) (hx : x ∈ cylinders D) :
    ∀ᶠ n in atTop, approx D C n x = x := by
  obtain ⟨m, f, hf⟩ := hx
  filter_upwards [eventually_ge_atTop m] with n hn
  apply D.ι_injective
  rw [approx_read, fixes_earlier C hn f _ hf]

theorem normalized_sequence (hd : Dense (cylinders D)) (c : ℕ → ℝ)
    (hc : ∀ n, 1 ≤ c n) (hl : Tendsto c atTop (𝓝 1))
    (hbound : ∀ n x, ‖approx D C n x‖ ≤ c n * ‖x‖) :
    ∃ R : ℕ → D.X →L[ℝ] D.X,
      (∀ i, FiniteDimensional ℝ (LinearMap.range (R i).toLinearMap)) ∧
      (∀ i, ‖R i‖ ≤ 1) ∧ ∀ x, Tendsto (fun i => R i x) atTop (𝓝 x) := by
  let T (n : ℕ) := (approx D C n).mkContinuous (c n) (hbound n)
  let R (n : ℕ) := (c n)⁻¹ • T n
  have hp (n : ℕ) := zero_lt_one.trans_le (hc n)
  have hr (n : ℕ) : ‖R n‖ ≤ 1 := by
    apply (R n).opNorm_le_bound zero_le_one
    intro x
    change ‖(c n)⁻¹ • (approx D C n x)‖ ≤ 1 * ‖x‖
    rw [norm_smul, one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hp n).le),
      inv_mul_le_iff₀ (hp n)]
    exact hbound n x
  refine ⟨R, fun n => ?_, hr, fun x => ?_⟩
  · have := finite_rank D C n
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (approx D C n))
    rintro y ⟨z, rfl⟩
    exact ⟨(c n)⁻¹ • z, map_smul _ _ _⟩
  · have hpt : ∀ y ∈ cylinders D, Tendsto (fun n => R n y) atTop (𝓝 y) := by
      intro y hy
      have h := (hl.inv₀ one_ne_zero).smul (tendsto_const_nhds (x := y))
      rw [inv_one, one_smul] at h
      refine h.congr' ?_
      filter_upwards [fixes_cylinders D C y hy] with n hn
      change (c n)⁻¹ • y = (c n)⁻¹ • approx D C n y
      rw [hn]
    exact (contractions_uniformOnCompact_of_dense hr hd hpt (isCompact_singleton (x := x))).tendsto_at
      (Set.mem_singleton x)

end BL.A1.Fourier

