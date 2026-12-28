import Lean_Code.Dyadic.Basis.Projections

/-! # Countability of unconditional bases in separable spaces -/

open Filter Topology TopologicalSpace Classical
noncomputable section

namespace BL.Q6

variable {ι κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ι ℝ X)

include b in
theorem countable_basis [SeparableSpace X] : Countable ι := by
  let d := denseSeq X
  have hc : (⋃ n : ℕ, Function.support (fun i => b.coord i (d n) • b i)).Countable :=
    Set.countable_iUnion fun n => (b.expansion (d n)).summable.countable_support
  apply Set.countable_univ_iff.mp
  apply hc.mono
  intro i _
  by_contra hn
  have he (n) : b.coord i (d n) = 0 := by
    have hz : b.coord i (d n) • b i = 0 := by
      by_contra hne
      exact hn (Set.mem_iUnion.mpr ⟨n,hne⟩)
    exact (smul_eq_zero.mp hz).resolve_right ((basis_of_schauder b).ne_zero i)
  have heq := (denseRange_denseSeq X).equalizer (b.coord i).continuous
    (continuous_const (y := (0 : ℝ))) (funext he)
  simpa [b.ortho] using congrFun heq (b i)

def reindex (e : κ ≃ ι) : UnconditionalSchauderBasis κ ℝ X where
  basis i := b (e i)
  coord i := b.coord (e i)
  ortho i j := by simp [b.ortho,Pi.single_apply]
  expansion x := (e.hasSum_iff).mpr (b.expansion x)

include b in
theorem finite_of_finite_basis [Finite ι] : FiniteDimensional ℝ X := by
  let M := Submodule.span ℝ (Set.range b.basis)
  let _ : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have ht : M = ⊤ := eq_top_iff.mpr fun x _ =>
    M.closed_of_finiteDimensional.closure_subset (dense_basis b x)
  exact FiniteDimensional.of_surjective M.subtype
    (LinearMap.range_eq_top.mp (M.range_subtype.trans ht))

theorem nat_basis [SeparableSpace X] [CompleteSpace X] {v : ι → X} (hv : basis v)
    (hinf : ¬FiniteDimensional ℝ X) : Nonempty (UnconditionalSchauderBasis ℕ ℝ X) := by
  obtain ⟨b,_⟩ := (basis_iff v).mp hv
  let _ : Countable ι := countable_basis b
  let _ : Infinite ι := ⟨fun _ => hinf (finite_of_finite_basis b)⟩
  exact ⟨reindex b (Classical.choice (inferInstance : Nonempty (ℕ ≃ ι)))⟩

end BL.Q6
