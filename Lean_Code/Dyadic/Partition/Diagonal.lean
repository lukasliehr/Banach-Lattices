import Lean_Code.Dyadic.Partition.Lift
import Lean_Code.Approximation.Trace.Diagonal

/-!
# The diagonal estimate for a projection onto a disjoint span

Apply the finite signed-sum estimate to a norming functional composed with
each component projection. The only sums used in the estimate are finite.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [NormedSpace ℝ X] [PosSMulMono ℝ X] in
theorem disjoint_dominate {ι : Type*} (s : Finset ι) (x y : ι → X)
    (hd : Pairwise (fun i j => DisjointVec (x i) (x j))) (he : ∀ i, |y i| ≤ |x i|) :
    ‖∑ i ∈ s, y i‖ ≤ ‖∑ i ∈ s, x i‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_sum_of_disjoint s x (fun _ _ _ _ hij => hd hij)]
  exact (BL.abs_sum_le s y).trans (Finset.sum_le_sum (fun i _ => he i))

omit [HasSolidNorm X] in
private theorem abs_smul_le_of_unit {r : ℝ} (hr : |r| ≤ 1) (x : X) :
    |r • x| ≤ |x| :=
  (F1.Upgrade.abs_smul_le _ _).trans (smul_le_of_le_one_left (abs_nonneg _) hr)

theorem signed_projection_bound {ι : Type*} (s : Finset ι) (Q : ι → X →L[ℝ] X)
    (hq : ∀ i, IsBandProjection (Q i))
    (horth : ∀ i j, i ≠ j → ∀ z, Q i (Q j z) = 0)
    (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) (x : X) :
    ‖∑ i ∈ s, a i • Q i x‖ ≤ ‖x‖ := by
  have hd : Pairwise (fun i j => DisjointVec |Q i x| |Q j x|) := by
    intro i j hij
    simpa only [DisjointVec, abs_abs] using
      (hq i).disjoint ((hq i).idem x) (horth i j hij x)
  apply norm_le_norm_of_abs_le_abs
  refine (BL.abs_sum_le s _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => abs_smul_le_of_unit (ha i) (Q i x))).trans
    (disjoint_sum_le _ (fun i => abs_nonneg (Q i x)) hd (abs_nonneg x)
      (fun i => (hq i).abs_le x) s)

/-- Diagonal extraction for an arbitrary bounded map between the disjoint
input family and the family of disjoint component projections. -/
theorem projection_diagonal (s : Finset ℕ) (Q : ℕ → X →L[ℝ] X)
    (hq : ∀ i, IsBandProjection (Q i))
    (horth : ∀ i j, i ≠ j → ∀ z, Q i (Q j z) = 0)
    (P : X →L[ℝ] X) (x : ℕ → X) (hd : Pairwise (fun i j => DisjointVec (x i) (x j))) :
    ‖∑ i ∈ s, Q i (P (x i))‖ ≤ ‖P‖ * ‖∑ i ∈ s, x i‖ := by
  let z := ∑ i ∈ s, Q i (P (x i))
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℝ z
  have hu (a : ↥s → ℝ) (ha : ∀ i, |a i| ≤ 1) :
      ‖∑ i : ↥s, a i • x i‖ ≤ ‖∑ i ∈ s, x i‖ := by
    rw [← Finset.sum_coe_sort s x]
    exact disjoint_dominate _ (fun i : ↥s => x i) _
      (fun _ _ h => hd (fun e => h (Subtype.ext e))) (fun i => abs_smul_le_of_unit (ha i) _)
  have hv (a : ↥s → ℝ) (ha : ∀ i, |a i| ≤ 1) :
      ‖∑ i : ↥s, a i • f.comp (Q i)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    have h := signed_projection_bound Finset.univ (fun i : ↥s => Q i)
      (fun i => hq i) (fun i j hij => horth i j (fun e => hij (Subtype.ext e))) a ha y
    have h' := (f.le_of_opNorm_le hf _).trans (mul_le_mul_of_nonneg_left h zero_le_one)
    rw [sum_apply]
    simpa only [map_sum, map_smul, smul_apply, ContinuousLinearMap.comp_apply] using h'
  have hb := A1.signed_diagonal_bound (fun i : ↥s => x i) (fun i => f.comp (Q i))
    zero_le_one hu hv P
  have eq : ∑ i : ↥s, f.comp (Q i) (P (x i)) = ‖z‖ := by
    change f z = ‖z‖ at he
    rw [← he]
    simp only [ContinuousLinearMap.comp_apply, z, map_sum]
    exact Finset.sum_coe_sort s (fun i => f (Q i (P (x i))))
  rw [eq, abs_of_nonneg (norm_nonneg _), one_mul, mul_comm] at hb
  exact hb

namespace CutSystem

variable {V : X →L[ℝ] RealLp 1} (S : CutSystem V)

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem component_on_span (x : ℕ → X) (hd : Pairwise (fun i j => DisjointVec (x i) (x j)))
    (i : ℕ) (f : X →L[ℝ] ℝ) (he : f (x i) = 1)
    (z : X) (hz : z ∈ (Submodule.span ℝ (range x)).topologicalClosure) :
    S.component (x i) z = f (S.component (x i) z) • x i := by
  let Q := S.component (x i)
  let L := Q - (f.comp Q).smulRight (x i)
  have hspan : Submodule.span ℝ (range x) ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Q (x j) - f (Q (x j)) • x i = 0
    by_cases h : i = j
    · subst j
      simp only [Q, S.component_self, he, one_smul, sub_self]
    · simp only [Q, S.component_other (hd h), map_zero, zero_smul, sub_zero]
  have hc : IsClosed (LinearMap.ker L.toLinearMap : Set X) :=
    isClosed_eq L.continuous continuous_const
  exact sub_eq_zero.mp (Submodule.topologicalClosure_minimal _ hspan hc hz)

end CutSystem
end BL.Q8
