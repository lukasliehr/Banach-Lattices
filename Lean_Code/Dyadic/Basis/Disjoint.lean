import Lean_Code.Dyadic.Basis.Compress
import Lean_Code.Dyadic.Reflexive.Order

/-! # Disjoint sums and adjoint band projections -/

open Filter Topology
open scoped BL
noncomputable section

namespace BL.Q6
open BL.Q8

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Every disjoint family with norm-bounded finite sums is unconditionally
summable in a reflexive Banach lattice. -/
theorem disjoint_summable [CompleteSpace X] (hr : Reflexive X) (v : ι → X)
    (hd : Pairwise fun i j => DisjointVec (v i) (v j))
    {C : ℝ} (hb : ∀ s : Finset ι, ‖∑ i ∈ s, v i‖ ≤ C) :
    Summable v := by
  classical
  have he (s : Finset ι) : ‖∑ i ∈ s, v i‖ = ‖∑ i ∈ s, |v i|‖ := by
    rw [← norm_abs_eq_norm,abs_sum_of_disjoint s v (fun _ _ _ _ hij => hd hij)]
  have hs : Summable (fun i => |v i|) := by
    obtain ⟨x,_,hx⟩ := hr.increasing (fun s : Finset ι => ∑ i ∈ s, |v i|)
      (fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _))
      C (fun s => (he s).ge.trans (hb s))
    exact ⟨x,hx⟩
  apply summable_iff_vanishing_norm.mpr
  simpa only [he] using summable_iff_vanishing_norm.mp hs

def adj (P : X →L[ℝ] X) : Dual X →L[ℝ] Dual X :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip P

theorem adj_band {P : X →L[ℝ] X} (hp : IsBandProjection P) :
    IsBandProjection (adj P) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf
    exact dual_nonneg_iff.mpr fun _ hx => dual_nonneg_iff.mp hf _ (hp.pos hx)
  · intro f hf
    exact dual_le_iff.mpr fun _ hx => dual_mono_iff.mpr hf (hp.le hx)
  · intro f
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg f (hp.idem x)

theorem disjoint_of_incl {x y : X} (hd : DisjointVec (incl X x) (incl X y)) :
    DisjointVec x y := by
  have h (z : X) : incl X |z| = |incl X z| := bidual_abs z
  apply le_antisymm _ (le_inf (abs_nonneg x) (abs_nonneg y))
  apply (incl_le_iff _ _).mp
  rw [map_zero,← show |incl X x| ⊓ |incl X y| = 0 from hd,← h,← h]
  exact le_inf ((incl_le_iff _ _).mpr inf_le_left) ((incl_le_iff _ _).mpr inf_le_right)

end BL.Q6
