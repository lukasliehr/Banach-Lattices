import Lean_Code.Core.Band

/-!
# Compression to the diagonal of disjoint band projections

Starting with T, replace it by its average with the conjugate by a band
sign. The resulting block diagonal operator has norm at most ‖T‖. We
iterate this construction over the prescribed finite set of bands.
-/

open Filter Topology Finset
noncomputable section

namespace BL.Q6

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

theorem principal_orthogonal (hc : IsDedekindComplete X) {u v : X} (hd : DisjointVec u v)
    (x : X) : principalProj hc u (principalProj hc v x) = 0 := by
  apply principalProj_kill
  exact principalProj_mem hc v x u (show u ∈ disjointComplement ({v} : Set X) by
    intro y hy
    rwa [Set.mem_singleton_iff.mp hy])

omit [PosSMulMono ℝ X] in
private theorem average_bound (P T : X →L[ℝ] X) (hp : IsBandProjection P) :
    ‖P.comp (T.comp P) + (bandCompl P).comp (T.comp (bandCompl P))‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let S := P - bandCompl P
  have hn (z : X) : ‖S z‖ = ‖z‖ := hp.sign_norm z
  have h (z : X) : S z = P z - (z - P z) := rfl
  have he : (P.comp (T.comp P) + (bandCompl P).comp (T.comp (bandCompl P))) x =
      (1/2 : ℝ) • (T x + S (T (S x))) := by
    simp only [add_apply,ContinuousLinearMap.comp_apply,bandCompl_apply,h,map_sub]
    module
  have hb : ‖S (T (S x))‖ ≤ ‖T‖ * ‖x‖ := by
    rw [hn,← hn x]
    exact T.le_opNorm _
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le (T x) (S (T (S x))),hb,T.le_opNorm x]

variable (p : ι → X →L[ℝ] X) (hp : ∀ i, IsBandProjection (p i))
  (ho : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0)
include hp ho

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem band_sum (s : Finset ι) : IsBandProjection (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact IsBandProjection.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply (hp i).add ih
    intro x
    rw [_root_.sum_apply,map_sum]
    exact sum_eq_zero fun j hj => ho i j (ne_of_mem_of_not_mem hj hi).symm _

omit [PosSMulMono ℝ X] in
private theorem row_averages (s : Finset ι) (T : X →L[ℝ] X) :
    ∃ R : X →L[ℝ] X, ‖R‖ ≤ ‖T‖ ∧
      (∀ j, ∀ x, p j (R (p j x)) = p j (T (p j x))) ∧
      ∀ j ∈ s, ∀ x, p j (R x) = p j (T (p j x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T,le_rfl,fun _ _ => rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R,hr,hd,hs⟩ := ih
    let A := (p i).comp (R.comp (p i)) +
      (bandCompl (p i)).comp (R.comp (bandCompl (p i)))
    have he (x : X) : p i (A x) = p i (T (p i x)) := by
      simp only [A,add_apply,ContinuousLinearMap.comp_apply,bandCompl_apply,map_add,map_sub,
        (hp i).idem,sub_self,add_zero,hd]
    have hn (j) (hj : j ≠ i) (x : X) :
        p j (A x) = p j (R (x - p i x)) := by
      simp only [A,add_apply,ContinuousLinearMap.comp_apply,bandCompl_apply,map_add,map_sub,
        ho j i hj,zero_add,sub_zero]
    refine ⟨A,(average_bound _ R (hp i)).trans hr,?_,?_⟩
    · intro j x
      by_cases hj : j = i
      · rw [hj,he,(hp i).idem]
      rw [hn j hj,ho i j (Ne.symm hj),sub_zero,hd]
    · intro j hj x
      rcases mem_insert.mp hj with rfl | hj
      · exact he x
      have hji := ne_of_mem_of_not_mem hj hi
      rw [hn j hji,hs j hj,map_sub,ho j i hji,sub_zero]

omit [PosSMulMono ℝ X] in
theorem diagonal_bound (s : Finset ι) (T : X →L[ℝ] X) (x : X) :
    ‖∑ i ∈ s, p i (T (p i x))‖ ≤ ‖T‖ * ‖x‖ := by
  obtain ⟨R,hr,_,h⟩ := row_averages p hp ho s T
  have he : ∑ i ∈ s, p i (T (p i x)) = (∑ i ∈ s, p i) (R x) := by
    rw [_root_.sum_apply]
    exact sum_congr rfl fun i hi => (h i hi x).symm
  rw [he]
  exact ((band_sum p hp ho s).norm_le _).trans (R.le_of_opNorm_le hr x)

end BL.Q6
