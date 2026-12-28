import Lean_Code.Approximation.Weighted.Density
import Lean_Code.Approximation.Product.Defs

/-!
# Density of prefix tables on the product probability space

Extending a prefix by zeros approximates the identity in the product
topology. On continuous functions this gives uniform approximation.
Density in L² and clipping then yield density in the weighted norm.
-/

open Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section

namespace BL.A1.Weighted

private def completePrefix (n : ℕ) (u : Prefix n) : Ω :=
  fun i => if h : i ≤ n then u ⟨i, Nat.lt_succ_of_le h⟩ else 0

private def prefixMap (n : ℕ) : C(Ω, Ω) where
  toFun x := completePrefix n (pref n x)
  continuous_toFun := by
    apply continuous_pi
    intro i
    by_cases h : i ≤ n
    · simp only [completePrefix, dif_pos h, pref]
      exact continuous_apply _
    · simp only [completePrefix, dif_neg h]
      exact continuous_const

private theorem prefix_tendsto (x : Ω) :
    Tendsto (fun p : ℕ × Ω => prefixMap p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto (fun p : ℕ × Ω => p.2 i) (atTop ×ˢ 𝓝 x) (𝓝 (x i)) :=
    ((continuous_apply i).tendsto x).comp tendsto_snd
  apply ht.congr'
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop i)] with p hp
  change p.2 i = completePrefix p.1 (pref p.1 p.2) i
  rw [completePrefix, dif_pos hp]
  rfl

private theorem prefix_comp_tendsto (f : C(Ω, ℝ)) :
    Tendsto (fun n => f.comp (prefixMap n)) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have h₁ : Tendsto (fun p : ℕ × Ω => f p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (f.continuous.tendsto x).comp tendsto_snd
  have h₂ := (f.continuous.tendsto x).comp (prefix_tendsto x)
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

instance productL2Separable : SeparableSpace (H μ) :=
  (ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by norm_num)).separableSpace
    (ContinuousMap.toLp 2 μ ℝ).continuous

theorem dense_prefix_L2 :
    Dense {g : H μ | ∃ (n : ℕ) (f : Prefix n → ℝ), ⇑g =ᵐ[μ] fun w => f (pref n w)} := by
  intro x
  have h := ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by norm_num)
  refine closure_minimal ?_ isClosed_closure (h x)
  rintro _ ⟨f, rfl⟩
  have ht := ((ContinuousMap.toLp 2 μ ℝ).continuous.tendsto f).comp (prefix_comp_tendsto f)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
  exact ⟨n, fun u => f (completePrefix n u),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f.comp (prefixMap n))⟩

/-- Prefix tables are dense for every admissible family of weights on
the given product. In particular this applies to `I = RectIndex`. -/
theorem dense_prefix {I : Type} (D : Weighted μ I) :
    Dense {x : D.X | ∃ (n : ℕ) (f : Prefix n → ℝ), ⇑(D.ι x) =ᵐ[μ] fun w => f (pref n w)} := by
  apply D.dense_of_L2 dense_prefix_L2
  rintro C _ g ⟨n, f, hf⟩
  refine ⟨n, fun u => (f u ⊓ C) ⊔ -C, ?_⟩
  filter_upwards [clip_ae C g, hf] with x h₁ h₂
  rw [h₁, h₂]

end BL.A1.Weighted
