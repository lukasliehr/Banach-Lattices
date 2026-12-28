import Lean_Code.Dyadic.Weak.Bound

/-! # Extracting regions detected by weak-star null probes -/

open Filter Topology MeasureTheory Finset
open scoped BL ENNReal RealInnerProductSpace
noncomputable section
namespace BL.Q3.Weak
open BL.Q8 BL.Q8.Spec BL.Q8.Spec.Space

variable {P : Spec} {H M : ℕ → ℝ}

theorem normalize_failure (T : P.Space →L[ℝ] P.Space) (x : ℕ → P.Space)
    (hb : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C)
    (hw : ∀ f : P.Space →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0))
    (hbad : ¬Tendsto (fun n => ‖(T (x n)).val‖) atTop (𝓝 0)) :
    ∃ (y : ℕ → P.Space) (ε : ℝ), 0 < ε ∧ (∀ i, ‖y i‖ ≤ 1) ∧
      (∀ f : Probe, Tendsto (fun i => f (T (y i)).val) atTop (𝓝 0)) ∧
      ∀ i, ε ≤ ‖(T (y i)).val‖ := by
  obtain ⟨C,hC⟩ := hb
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [Metric.tendsto_nhds] at hbad
  push Not at hbad
  obtain ⟨ε,hε,hbad⟩ := hbad
  obtain ⟨q,hq,hlo⟩ := extraction_of_frequently_atTop hbad
  let r := (C+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun i => r • x (q i),r*ε,by positivity,?_,?_,?_⟩
  · intro i
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < C+1)).mpr (by linarith [hC (q i)])
  · intro f
    have hu := ((hw (f.comp ((toL1 P).comp T))).comp hq.tendsto_atTop).const_smul r
    rw [smul_zero] at hu
    simp only [map_smul,val_smul]
    exact hu
  · intro i
    rw [map_smul,val_smul,norm_smul,Real.norm_of_nonneg hr.le]
    apply mul_le_mul_of_nonneg_left _ hr.le
    simpa using hlo i

/-- Dual probes detect all indicators of subsets of the selected regions.
Both the region size and the detection threshold have uniform lower bounds. -/
theorem detected (h : P.SquareBound) (hr : P.Regular)
    (hHlim : Tendsto H atTop atTop) (hM : ∀ k, 0 < M k) (htail : StageTail h H M)
    (T : P.Space →L[ℝ] P.Space) (x : ℕ → P.Space)
    (hb : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C)
    (hw : ∀ f : P.Space →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0))
    (hbad : ¬Tendsto (fun n => ‖(T (x n)).val‖) atTop (𝓝 0)) :
    ∃ (g : ℕ → Probe) (B : ℕ → Set unitInterval) (a : ℝ),
      StarNull g ∧ (∀ i, ‖g i‖ ≤ 2) ∧ (∀ i, MeasurableSet (B i)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ μI.real (B i)) ∧ 0 < a ∧
      ∀ i (A : Set unitInterval) (hA : MeasurableSet A), A ⊆ B i →
        a * μI.real A ≤ g i (T (embed h (indicLp 2 hA))).val := by
  obtain ⟨y,ε,hε,hy,hw',hlo⟩ := normalize_failure T x hb hw hbad
  obtain ⟨g,q,hnull,hg,hlarge⟩ := probes (fun i => (T (y i)).val) hw' hε hlo
  obtain ⟨R,hR,hclip⟩ := clip_uniform h hr hHlim hM htail T (ε/8) (by positivity)
  let L := (toL1 P).comp (T.comp (embed h))
  let a := (ε/4) / R / 3
  have ha : 0 < a := by unfold a; positivity
  have hvec (i) : 3*a ≤ ‖toOne 2 (vector L (g i))‖ := by
    obtain ⟨z,hz,herr⟩ := hclip _ (hy (q i))
    have he := ((Real.le_norm_self _).trans
      ((g i).le_of_opNorm_le (hg i) (T (y (q i) - embed h z)).val)).trans
        (mul_le_mul_of_nonneg_left herr (by norm_num))
    rw [map_sub,val_sub,map_sub] at he
    have ht : ε/4 ≤ g i (L z) := by
      change ε/4 ≤ g i (T (embed h z)).val
      linarith [hlarge i]
    rw [read_vector] at ht
    have hle := (ht.trans (le_abs_self _)).trans (inner_limit _ _ R hz)
    exact (show 3*a = ε/4/R by unfold a; ring).le.trans ((div_le_iff₀ hR).mpr hle)
  choose u B hu hB hm htest using fun i => orient L (g i) (hg i) ha (hvec i)
  refine ⟨u,B,a,?_,?_,hB,⟨_,by positivity,hm⟩,ha,htest⟩
  · intro z
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (hnull z)).congr'
      (Eventually.of_forall fun i => ?_)
    rcases hu i with h | h <;> simp [h]
  · intro i
    rcases hu i with h | h <;> simpa [h] using hg i

end BL.Q3.Weak
end
