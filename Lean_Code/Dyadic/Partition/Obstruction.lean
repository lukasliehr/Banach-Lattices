import Lean_Code.Dyadic.Partition.Diagonal

/-!
# No projection onto a disjoint span in a function ideal with cut separation

Cut the i-th vector at a point where the i-th component
functional is one half. Both halves are then equivalent to the original
sequence by finite diagonal extraction. Their supports contradict the
assumed separation across a moving cut.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [HasSolidNorm X] in
private theorem disjoint_smul {x : ℕ → X}
    (hd : Pairwise (fun i j => DisjointVec (x i) (x j))) (a : ℕ → ℝ) :
    Pairwise (fun i j => DisjointVec (a i • x i) (a j • x j)) :=
  fun i j h => (((hd h).smul_left (a i)).symm.smul_left (a j)).symm

namespace CutSystem

variable {V : X →L[ℝ] RealLp 1} (S : CutSystem V)

private theorem half_bound (x : ℕ → X)
    (hd : Pairwise (fun i j => DisjointVec (x i) (x j))) (P : X →L[ℝ] X)
    (u : ℕ → X) (hu : ∀ i (c : ℝ), |c • u i| ≤ |c • x i|)
    (hhalf : ∀ i, S.component (x i) (P (u i)) = (1/2 : ℝ) • x i)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ s, a i • u i‖ ≤ ‖∑ i ∈ s, a i • x i‖ ∧
    ‖∑ i ∈ s, a i • x i‖ ≤ 2 * ‖P‖ * ‖∑ i ∈ s, a i • u i‖ := by
  refine ⟨disjoint_dominate _ _ _ (disjoint_smul hd a) (fun i => hu i (a i)), ?_⟩
  have hdom (i) : |u i| ≤ |x i| := by simpa using hu i (1 : ℝ)
  have hdu : Pairwise (fun i j => DisjointVec (u i) (u j)) :=
    fun i j h => ((hd h).mono_left (hdom i)).mono_right (hdom j)
  have he := projection_diagonal s (fun i => S.component (x i))
    (fun i => S.component_band _) (fun _ _ h => S.component_kill (hd h))
    P _ (disjoint_smul hdu a)
  have hsm (i) : S.component (x i) (P (a i • u i)) = (1/2 : ℝ) • (a i • x i) := by
    rw [map_smul, map_smul, hhalf, smul_comm]
  simp only [hsm, ← Finset.smul_sum, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at he
  linarith

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
private theorem halves (x : ℕ → X) (hx : ∀ i, ‖x i‖ = 1)
    (hd : Pairwise (fun i j => DisjointVec (x i) (x j)))
    (P : X →L[ℝ] X) (hfix : ∀ i, P (x i) = x i)
    (hran : ∀ z, P z ∈ (Submodule.span ℝ (range x)).topologicalClosure)
    (hsmall : SmallCuts V) :
    ∃ t : ℕ → I, ∀ i, S.component (x i) (P (S.initial (t i) (x i))) = (1/2 : ℝ) • x i := by
  have aux (i : ℕ) : ∃ t : I, S.component (x i) (P (S.initial t (x i))) = (1/2 : ℝ) • x i := by
    obtain ⟨f, _, hf⟩ := exists_dual_vector'' ℝ (x i)
    change f (x i) = ‖x i‖ at hf
    rw [hx] at hf
    let l := f.comp ((S.component (x i)).comp P)
    have hl : l (x i) = 1 := by simp only [l, ContinuousLinearMap.comp_apply, hfix,
      component_self, hf]
    obtain ⟨t, ht⟩ := S.halfway hsmall _ l hl
    exact ⟨t, (S.component_on_span x hd i f hf _ (hran _)).trans (congrArg (· • x i) ht)⟩
  exact Classical.axiomOfChoice aux

include S in
private theorem contradiction (hsmall : SmallCuts V) (hnull : DisjointNull V)
    (hsep : CutSeparated V) (x : ℕ → X) (hx : ∀ i, ‖x i‖ = 1)
    (hd : Pairwise (fun i j => DisjointVec (x i) (x j)))
    (P : X →L[ℝ] X) (hfix : ∀ i, P (x i) = x i)
    (hran : ∀ z, P z ∈ (Submodule.span ℝ (range x)).topologicalClosure) : False := by
  obtain ⟨t, ht⟩ := S.halves x hx hd P hfix hran hsmall
  let u := fun i => S.initial (t i) (x i)
  let v := fun i => x i - u i
  have hu (i) (c : ℝ) : |c • u i| ≤ |c • x i| := by
    unfold u
    rw [← map_smul]
    exact (S.initial_band _).abs_le _
  have hv (i) (c : ℝ) : |c • v i| ≤ |c • x i| := by
    unfold v u
    rw [smul_sub, ← map_smul]
    exact (S.initial_band _).compl.abs_le _
  have ht' (i) : S.component (x i) (P (v i)) = (1/2 : ℝ) • x i := by
    unfold v u
    rw [map_sub, hfix, map_sub, S.component_self, ht]
    module
  have bu := S.half_bound x hd P u hu ht
  have bv := S.half_bound x hd P v hv ht'
  have sem (z : ℕ → X) (h : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ s, a i • z i‖ ≤ ‖∑ i ∈ s, a i • x i‖ ∧
      ‖∑ i ∈ s, a i • x i‖ ≤ 2 * ‖P‖ * ‖∑ i ∈ s, a i • z i‖) : Semi z := by
    refine ⟨1 / (2 * ‖P‖ + 1), 1, by positivity, ?_⟩
    intro i
    have hh := h {i} (fun _ => 1)
    simp only [Finset.sum_singleton, one_smul, hx] at hh
    refine ⟨(div_le_iff₀ (by positivity : 0 < 2 * ‖P‖ + 1)).mpr ?_, hh.1⟩
    linarith [hh.2, norm_nonneg (z i)]
  have null (z : ℕ → X) (hz : ∀ i, ‖V (z i)‖ ≤ ‖V (x i)‖) :
      Tendsto (fun n => ‖V (z n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hz (hnull x hx hd)
  have hnu := null u (fun i => by rw [show V (u i) = _ from S.initial_image _ _]; exact cut_norm _ _)
  have hnv := null v (fun i => by
    unfold v u
    rw [map_sub, S.initial_image, ← cut_compl]
    exact cut_norm _ _)
  have hi (i) : cut (measurableSet_Iic (a := t i)) (V (u i)) = V (u i) := by
    unfold u
    rw [S.initial_image, (cut_band _).idem]
  have ho (i) : cut (measurableSet_Iic (a := t i)) (V (v i)) = 0 := by
    unfold v
    rw [map_sub, map_sub, hi]
    exact sub_eq_zero.mpr (S.initial_image _ _).symm
  apply hsep u v t (sem u bu) (sem v bv) hnu hnv hi ho
  exact ⟨⟨2 * ‖P‖, by positivity, fun s a => (bu s a).1.trans (bv s a).2⟩,
    ⟨2 * ‖P‖, by positivity, fun s a => (bv s a).1.trans (bu s a).2⟩⟩

end CutSystem

/-- No projection onto the closed span of an infinite disjoint sequence of
nonzero vectors. Only the fixed-point and image properties of P are used. -/
theorem noProjection (V : X →L[ℝ] RealLp 1) (hV : Function.Injective V)
    (hav : ∀ x, V |x| = |V x|) (hideal : IsLatticeIdeal V.range)
    (hsmall : SmallCuts V) (hnull : DisjointNull V) (hsep : CutSeparated V)
    (x : ℕ → X) (hx : ∀ i, x i ≠ 0) (hd : Pairwise (fun i j => DisjointVec (x i) (x j)))
    (P : X →L[ℝ] X) (hfix : ∀ i, P (x i) = x i)
    (hran : ∀ z, P z ∈ (Submodule.span ℝ (range x)).topologicalClosure) : False := by
  obtain ⟨S⟩ := lift_cuts V hV hav hideal
  let z (i : ℕ) := ‖x i‖⁻¹ • x i
  have hz (i) : ‖z i‖ = 1 := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx i))]
  have hin : Submodule.span ℝ (range x) ≤ Submodule.span ℝ (range z) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have he : ‖x i‖ • z i = x i := smul_inv_smul₀ (norm_ne_zero_iff.mpr (hx i)) _
    exact he ▸ (Submodule.span ℝ (range z)).smul_mem ‖x i‖ (Submodule.subset_span (mem_range_self i))
  refine S.contradiction hsmall hnull hsep z hz (disjoint_smul hd (fun i => ‖x i‖⁻¹))
    P ?_ (fun y => Submodule.topologicalClosure_mono hin (hran y))
  intro i
  unfold z
  rw [map_smul, hfix]

end BL.Q8
