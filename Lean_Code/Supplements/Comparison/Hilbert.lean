import Lean_Code.Supplements.Comparison.Separation
import Lean_Code.Free.Upgrade.Compact

/-! # Weakly compact generation and a nonseparable L¹ image of ℓ² -/

open Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section

namespace BL.F1
universe u

/-- Each functional is large on at most finitely many Hilbert basis
vectors at any fixed positive threshold. -/
theorem offFinite_hilbert_basis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H) :
    OffFinite (Set.range b) := by
  intro f ε hε
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  have hsum : Summable (fun i => (b.repr x i)^2) := by
    simpa [Real.norm_eq_abs] using
      (lp.memℓp (b.repr x)).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  have he : ∀ᶠ i in cofinite, (b.repr x i)^2 < ε^2 :=
    hsum.tendsto_cofinite_zero.eventually_lt_const (by positivity)
  have hs := (eventually_cofinite.mp he).image b
  apply hs.subset
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  refine ⟨i,?_,rfl⟩
  rw [InnerProductSpace.toDual_apply_apply,real_inner_comm,← b.repr_apply_apply] at hi
  exact not_lt.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le hi 2)

/-- The Hilbert basis with the origin adjoined is weakly compact and
linearly dense. -/
theorem hilbert_wcg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : WCG H := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ H
  refine ⟨insert 0 (Set.range b),(offFinite_hilbert_basis b).compact,?_⟩
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set H) := by
    intro x
    change x ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure
    rw [b.dense_span]
    exact Submodule.mem_top
  exact hd.mono (Submodule.span_mono (Set.subset_insert _ _))

/-- For any uncountable index set the real Hilbert sum is WCG and
has a contractive linear image of nonseparable range in L¹ of a
probability space. -/
theorem hilbertIntegralImage (Γ : Type u) [Uncountable Γ] :
    WCG ↥(lp (fun _ : Γ => ℝ) 2) ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T : lp (fun _ : Γ => ℝ) 2 →L[ℝ] Lp ℝ 1 μ),
        ‖T‖ ≤ 1 ∧ ¬ IsSeparable (Set.range T) :=
  ⟨hilbert_wcg _,Γ → Bool,inferInstance,Rademacher.μ Γ,inferInstance,
    Rademacher.operator Γ,Rademacher.contraction Γ,Rademacher.nonseparable Γ⟩

end BL.F1
