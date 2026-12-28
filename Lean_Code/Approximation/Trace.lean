import Lean_Code.Approximation.Compact
import Lean_Code.Approximation.Trace.Diagonal
import Lean_Code.Approximation.Trace.Drop

/-!
# Consequences of diagonal estimates for positive approximation and nuclear trace

The two applications use the same expansion. These results isolate the exact
finite-level hypotheses needed from a construction of a lattice. An alternate
entry point takes a scalar inequality between two summable series directly.
-/

open Filter Topology

namespace BL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace A2

/-- The MAP suffices to define the trace of every countable nuclear expansion. -/
theorem hasTrace_of_map [CompleteSpace X] (hmap : HasMetricApproximationProperty X)
    {ι : Type} [Countable ι] (D : Representation X ι) : HasTrace D.op D.trace := by
  refine ⟨⟨ι, inferInstance, D, rfl⟩, ?_⟩
  intro κ E he
  refine trace_unique_of_ap ?_ he
  intro K hK ε hε
  obtain ⟨S, hfin, _, hS⟩ := hmap K hK ε hε
  exact ⟨S, hfin, hS⟩

variable [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [HasSolidNorm X]

/-- A flattened version of the argument. D can be any countable summable
rectangle family. E can be finite or countable. -/
theorem of_pairing_inequality (hmap : HasMetricApproximationProperty X)
    {ι κ : Type} [Countable ι] [Countable κ] (D : Representation X ι)
    (E : Representation X κ) (hd : ∀ i, 0 ≤ D.g i) (he : ∀ j, 0 ≤ E.g j)
    (hz : ∀ i, D.φ i (D.g i) = 0) (hm : E.trace = 1)
    (hineq : ∀ S : X →L[ℝ] X, Monotone S → IsCompactOperator S → E.pair S ≤ D.pair S) :
    Monotone (D.op - E.op) ∧ HasTrace (D.op - E.op) (-1) ∧
      A1.CompactObstruction X ∧ ¬HasPositiveApproximationProperty X := by
  let U := D.difference E
  have ht : U.trace = -1 := by
    have hz' : D.trace = 0 := by simp [Representation.trace, hz]
    unfold U
    rw [Representation.trace_difference, hm, hz', zero_sub]
  have hp (S : X →L[ℝ] X) (hS : Monotone S) (hk : IsCompactOperator S) :
      0 ≤ U.pair S := by
    unfold U
    rw [Representation.pair_difference]
    exact sub_nonneg.mpr (hineq S hS hk)
  have hg (i) : 0 ≤ U.g i := by
    rcases i with i | i
    · exact hd i
    · exact he i
  have hobs := obstruction_of_pair_nonneg U hg (by rw [ht]; norm_num) hp
  rw [← D.op_difference E]
  exact ⟨positive_of_pair_nonneg U hp, ht ▸ hasTrace_of_map hmap U, hobs, hobs.not_pap⟩

end A2

variable [Lattice X] [PosSMulMono ℝ X]
    {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]

namespace A1

/-- One compact positive test set, obtained without using an approximation
property of the underlying lattice. -/
theorem test_of_levels (D : Levels X I J) (hv : D.Vanishes) (hd : D.Drop) :
    CompactObstruction X :=
  A2.obstruction_of_pair_nonneg D.expansion D.expansion_nonneg
    (by rw [D.expansion_trace]; norm_num) (D.expansion_pair_nonneg hv hd)

/-- A finite-rank contraction net supplies MAP, while the diagonal estimates
exclude even approximation by positive compact maps. -/
theorem main_of_levels (D : Levels X I J) (hv : D.Vanishes) (hd : D.Drop)
    {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x)) :
    HasMetricApproximationProperty X ∧ CompactObstruction X ∧
      ¬HasPositiveApproximationProperty X := by
  have ht := test_of_levels D hv hd
  exact ⟨metricApproximation_of_contractions hfin hc hpt, ht, ht.not_pap⟩

end A1

namespace A2

variable [CompleteSpace X] [IsOrderedAddMonoid X] [HasSolidNorm X]

/-- The actual series of rectangles minus the initial diagonal has a
representation-independent trace of minus one. -/
theorem expansion_of_levels (D : A1.Levels X I J) (hv : D.Vanishes) (hd : D.Drop)
    (hmap : HasMetricApproximationProperty X) :
    Monotone D.expansion.op ∧ HasTrace D.expansion.op (-1) := by
  have ht := hasTrace_of_map hmap D.expansion
  rw [D.expansion_trace] at ht
  exact ⟨positive_of_pair_nonneg D.expansion (D.expansion_pair_nonneg hv hd), ht⟩

/-- The negative trace conclusion under the finite-level hypotheses of A1. -/
theorem main_of_levels (D : A1.Levels X I J) (hv : D.Vanishes) (hd : D.Drop)
    {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x)) :
    ∃ U : X →L[ℝ] X, Monotone U ∧ nuclear U ∧ HasTrace U (-1) := by
  obtain ⟨hp, ht⟩ := expansion_of_levels D hv hd
    (metricApproximation_of_contractions hfin hc hpt)
  exact ⟨D.expansion.op, hp, ht.1, ht⟩

end A2

/-- The shared application after discharging both operator hypotheses with
finite incidence, signed sums and individual cell bounds. -/
theorem consequences_of_covered_levels [CompleteSpace X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (D : A1.Levels X I J) (hcover : ∀ n, D.Cover n)
    {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x))
    {C B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n (a : I n → ℝ), (∀ i, |a i| ≤ 1) → ‖∑ i, a i • D.cell n i‖ ≤ C)
    (hf : ∀ n (a : I n → ℝ), (∀ i, |a i| ≤ 1) → ‖∑ i, a i • D.integral n i‖ ≤ B)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hcell : ∀ n i, ‖D.integral n i‖ ≤ b n) :
    HasMetricApproximationProperty X ∧ A1.CompactObstruction X ∧
      ¬HasPositiveApproximationProperty X ∧ Monotone D.expansion.op ∧
      A2.HasTrace D.expansion.op (-1) := by
  have hv := D.compact_diagonal hfin hc hpt hB hu hf hb hb0 hcell
  have hd := D.drop hcover
  obtain ⟨hm, ho, hp⟩ := A1.main_of_levels D hv hd hfin hc hpt
  exact ⟨hm, ho, hp, A2.expansion_of_levels D hv hd hm⟩

end BL
