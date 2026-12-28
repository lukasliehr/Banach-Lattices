import Lean_Code.Dyadic.Bands.Localize

/-! # Countable additivity and strong convergence of sums of disjoint bands -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable {ι : Type*} {P : ι → Y →L[ℝ] Y}

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem finiteBands (hp : ∀ i, IsBandProjection (P i))
    (ho : ∀ i j, i ≠ j → ∀ y, P i (P j y) = 0) (s : Finset ι) :
    IsBandProjection (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact IsBandProjection.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply (hp i).add ih
    intro x
    rw [_root_.sum_apply, map_sum]
    exact sum_eq_zero (fun j hj => ho i j (ne_of_mem_of_not_mem hj hi).symm _)

omit [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem finiteBands_apply (hp : ∀ i, IsBandProjection (P i))
    (ho : ∀ i j, i ≠ j → ∀ y, P i (P j y) = 0) (s : Finset ι) (i : ι) (hi : i ∈ s)
    (x : Y) : P i (∑ j ∈ s, P j x) = P i x := by
  rw [map_sum, sum_eq_single_of_mem i hi (fun j _ hj => ho i j hj.symm _), (hp i).idem]

theorem hasSum_bands_pos (hr : Q8.Reflexive Y) (hp : ∀ i, IsBandProjection (P i))
    (ho : ∀ i j, i ≠ j → ∀ y, P i (P j y) = 0) {x : Y} (hx : 0 ≤ x) :
    HasSum (fun i => P i x) (bandUnion hr.dedekind P x) := by
  let S (s : Finset ι) := ∑ i ∈ s, P i x
  have hm : Monotone S := fun _ _ h => sum_le_sum_of_subset_of_nonneg h
    (fun i _ _ => (hp i).pos hx)
  have hb (s : Finset ι) : ‖S s‖ ≤ ‖x‖ := by
    simpa only [_root_.sum_apply] using (finiteBands hp ho s).norm_le x
  obtain ⟨z,_,hz⟩ := hr.increasing S hm ‖x‖ hb
  let L := bandUnion hr.dedekind P
  have hL : IsBandProjection L := bandUnion_is _ _
  have hfix (i) (y) : L (P i y) = P i y :=
    ((hp i).range_le_iff hL).mp (range_le_bandUnion hr.dedekind P i) y
  have hfix' : L z = z := by
    apply tendsto_nhds_unique ((L.continuous.tendsto _).comp hz)
    exact hz.congr' (Eventually.of_forall fun s => by
      change S s = L (S s)
      simp only [S,map_sum,hfix])
  have hi (i) : P i z = P i x := by
    apply tendsto_nhds_unique (((P i).continuous.tendsto _).comp hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    exact (finiteBands_apply hp ho s i (singleton_subset_iff.mp hs) x).symm
  have hor : x - z ∈ disjointComplement (⋃ i, (bandRange (P i) : Set Y)) := by
    intro y hy
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hy
    exact ((hp i).disjoint (((hp i).mem_range_iff _).mp hi')
      (show P i (x-z) = 0 by rw [map_sub,hi,sub_self])).symm
  have he : L (x-z) = 0 := bandProj_kill hr.dedekind _ fun y hy => (hy _ hor).symm
  rw [map_sub,hfix',sub_eq_zero] at he
  rw [show bandUnion hr.dedekind P x = z from he]
  exact hz

theorem hasSum_bands (hr : Q8.Reflexive Y) (hp : ∀ i, IsBandProjection (P i))
    (ho : ∀ i j, i ≠ j → ∀ y, P i (P j y) = 0) (x : Y) :
    HasSum (fun i => P i x) (bandUnion hr.dedekind P x) := by
  simpa only [← map_sub, posPart_sub_negPart] using
    (hasSum_bands_pos hr hp ho (posPart_nonneg x)).sub
      (hasSum_bands_pos hr hp ho (negPart_nonneg x))

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem bandMeasure_pos {e : Y} (he : WeakUnit e) {φ : StrongDual ℝ Y}
    (hφ : StrictPositive φ) {B : Y →L[ℝ] Y} (hb : IsBandProjection B) (hne : B ≠ 0) :
    0 < φ (B e) :=
  hφ.2 _ (lt_of_le_of_ne (hb.pos he.1) (he.proj_ne_zero hb hne).symm)

theorem bandMeasure_additive (hr : Q8.Reflexive Y) (hp : ∀ i, IsBandProjection (P i))
    (ho : ∀ i j, i ≠ j → ∀ y, P i (P j y) = 0) (φ : StrongDual ℝ Y) (e : Y) :
    HasSum (fun i => φ (P i e)) (φ (bandUnion hr.dedekind P e)) :=
  (hasSum_bands hr hp ho e).map φ φ.continuous

theorem bandMeasure_null (hr : Q8.Reflexive Y) {e : Y} (he : WeakUnit e)
    {φ : StrongDual ℝ Y} (hφ : StrictPositive φ) {B : ℕ → Y →L[ℝ] Y}
    (hb : ∀ i, IsBandProjection (B i)) (ht : Tendsto (fun n => φ (B n e)) atTop (𝓝 0)) (y : Y) :
    Tendsto (fun n => ‖B n y‖) atTop (𝓝 0) := by
  have ht' := hφ.order_null hr _ e (fun i => (hb i).pos he.1) (fun i => (hb i).le he.1) ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := ((he.truncations hr (abs_nonneg y)).eventually
    (Metric.ball_mem_nhds _ (half_pos hε))).exists
  have hk' : ‖|y| - (|y| ⊓ k • e)‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact hk
  have hv : Tendsto (fun i => (k:ℝ) * ‖B i e‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht'.const_mul (k:ℝ)
  filter_upwards [hv.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _),← norm_abs_eq_norm,← (hb i).map_abs]
  have hu : ‖B i (|y| ⊓ k • e)‖ ≤ (k:ℝ) * ‖B i e‖ := by
    have hu := (hb i).mono (show |y| ⊓ k • e ≤ k • e from inf_le_right)
    rw [map_nsmul] at hu
    refine le_trans ?_ (norm_nsmul_le (n := k) (a := B i e))
    exact norm_le_norm_of_abs_le_abs ((abs_of_nonneg ((hb i).pos
      (le_inf (abs_nonneg y) (nsmul_nonneg he.1 k)))).le.trans (hu.trans (le_abs_self _)))
  have ht'' := (hb i).norm_le (|y| - (|y| ⊓ k • e))
  rw [map_sub] at ht''
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add (ht''.trans_lt hk')
    (hu.trans_lt hi)).trans_eq (add_halves ε))

end BL.Q3
