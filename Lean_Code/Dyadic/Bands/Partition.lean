import Lean_Code.Dyadic.Bands.Union

/-! # Splitting a nonatomic vector into small fragments -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable {R : Y →L[ℝ] Y} {φ : StrongDual ℝ Y}

/-- The strictly positive functional chooses the scalar making the
difference incomparable to zero. -/
theorem smaller_band (hφ : StrictPositive φ) (hc : IsDedekindComplete Y)
    {w : Y} (hw : 0 < w) (hna : ¬IsLatticeAtom w) :
    ∃ P : Y →L[ℝ] Y, IsBandProjection P ∧ 0 < P w ∧ φ (P w) ≤ φ w / 2 := by
  obtain ⟨z,hz,hzw,hne⟩ : ∃ z, 0 ≤ z ∧ z ≤ w ∧
      ¬∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t • w := by
    by_contra! h
    exact hna ⟨hw,h⟩
  let t := φ z / φ w
  have hw' := hφ.2 w hw
  have ht : 0 ≤ t := div_nonneg ((map_zero φ).ge.trans (hφ.1 hz)) hw'.le
  have ht' : t ≤ 1 := (div_le_one hw').mpr (hφ.1 hzw)
  let d := z - t • w
  have hd : d ≠ 0 := fun h => hne ⟨t,ht,ht',sub_eq_zero.mp h⟩
  have hd' : φ d = 0 := by
    rw [show d = _ from rfl, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw'.ne',
      sub_self]
  let P := principalProj hc d⁺
  have hp : IsBandProjection P := principalProj_is _ _
  have he : P d = d⁺ := principalProj_posPart hc d
  have hk (Q : Y →L[ℝ] Y) (hq : IsBandProjection Q) (h : Q w = 0) : Q d = 0 := by
    have hu : Q z = 0 := le_antisymm ((hq.mono hzw).trans_eq h) (hq.pos hz)
    change Q (z - t • w) = _
    rw [map_sub,map_smul,h,hu,smul_zero,sub_zero]
  have h₁ : 0 < P w := by
    apply lt_of_le_of_ne (hp.pos hw.le)
    intro h
    have hu := posPart_eq_zero.mp (he.symm.trans (hk P hp h.symm))
    exact hd (neg_eq_zero.mp (hφ.eq_zero (neg_nonneg.mpr hu) (by rw [map_neg,hd',neg_zero])))
  have h₂ : 0 < bandCompl P w := by
    apply lt_of_le_of_ne (hp.compl.pos hw.le)
    intro h
    have hu := hk (bandCompl P) hp.compl h.symm
    rw [bandCompl_apply,he,sub_eq_zero] at hu
    exact hd (hφ.eq_zero ((posPart_nonneg d).trans_eq hu.symm) hd')
  by_cases h : φ (P w) ≤ φ w / 2
  · exact ⟨P,hp,h₁,h⟩
  exact ⟨bandCompl P,hp.compl,h₂,by rw [bandCompl_apply,map_sub]; linarith⟩

theorem small_band (hr : Q8.Reflexive Y) (hφ : StrictPositive φ)
    (hR : IsBandProjection R) (hna : AtomlessOn R) {w : Y} (hw : 0 < w)
    (hfix : R w = w) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Y →L[ℝ] Y, IsBandProjection P ∧ 0 < P w ∧ ‖P w‖ < ε := by
  have hs (n : ℕ) : ∃ P : Y →L[ℝ] Y, IsBandProjection P ∧
      0 < P w ∧ φ (P w) ≤ (1/2 : ℝ)^n * φ w := by
    induction n with
    | zero => exact ⟨ContinuousLinearMap.id ℝ Y,IsBandProjection.id,hw,by simp⟩
    | succ n ih =>
      obtain ⟨P,hp,hp',hle⟩ := ih
      have hw' : R (P w) = P w := by rw [hR.commute hp,hfix]
      obtain ⟨Q,hq,hq',hu⟩ := smaller_band hφ hr.dedekind hp' (hna _ hw')
      refine ⟨Q.comp P,hq.comp hp,hq',?_⟩
      rw [ContinuousLinearMap.comp_apply, pow_succ]
      linarith
  obtain ⟨δ,hδ,hu⟩ := hφ.interval_small hr w ε hε
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * φ w) atTop (𝓝 0) := by
    simpa only [zero_mul] using summable_geometric_two.tendsto_atTop_zero.mul_const (φ w)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨P,hp,hp',hle⟩ := hs n
  exact ⟨P,hp,hp',hu _ hp'.le (hp.le hw.le) (hle.trans hn.le)⟩

/-- A maximal disjoint family of small projections exhausts the chosen
vector. The result is a summable family with a small remainder after a
suitable finite subsum. -/
theorem small_partition (hr : Q8.Reflexive Y) (hφ : StrictPositive φ)
    (hR : IsBandProjection R) (hna : AtomlessOn R) {w : Y} (hw : 0 ≤ w)
    (hfix : R w = w) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset (Y →L[ℝ] Y), (∀ P ∈ s, IsBandProjection P ∧ ‖P w‖ < ε) ∧
      (∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → ∀ y, P (Q y) = 0) ∧
      ‖w - ∑ P ∈ s, P w‖ < ε := by
  classical
  let good (S : Set (Y →L[ℝ] Y)) :=
    (∀ P ∈ S, IsBandProjection P ∧ ‖P w‖ < ε) ∧ S.Pairwise (fun P Q => ∀ x, P (Q x) = 0)
  obtain ⟨S,_,hm⟩ := zorn_subset_nonempty {S | good S} (by
    intro c hc hch _
    refine ⟨⋃₀ c,⟨?_,hch.pairwise_sUnion.mpr fun t ht => (hc ht).2⟩,
      fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro P hP
    obtain ⟨t,ht,hPt⟩ := Set.mem_sUnion.mp hP
    exact (hc ht).1 _ hPt) ∅ (by simp [good])
  have hs : good S := hm.1
  let P (i : S) := i.val
  have hp (i : S) : IsBandProjection (P i) := (hs.1 _ i.property).1
  have ho (i j : S) (hne : i ≠ j) : ∀ x, P i (P j x) = 0 :=
    hs.2 i.property j.property (fun h => hne (Subtype.ext h))
  let L := bandUnion hr.dedekind P
  have hL : IsBandProjection L := bandUnion_is _ _
  have hfull : L w = w := by
    by_contra hne
    let B := bandCompl L
    have hB : IsBandProjection B := hL.compl
    have hbw : 0 < B w := lt_of_le_of_ne (hB.pos hw)
      (fun h => hne (sub_eq_zero.mp h.symm).symm)
    have hfix' : R (B w) = B w := by rw [hR.commute hB,hfix]
    obtain ⟨Q,hq,hpos,hsmall⟩ := small_band hr hφ hR hna hbw hfix' ε hε
    let A := Q.comp B
    have ha : IsBandProjection A := hq.comp hB
    have hzero (D : Y →L[ℝ] Y) (hd : D ∈ S) (x : Y) : A (D x) = 0 := by
      have hu : L (D x) = D x := ((hs.1 _ hd).1.range_le_iff hL).mp
        (range_le_bandUnion hr.dedekind P ⟨D,hd⟩) x
      change Q (D x - L (D x)) = 0
      rw [hu,sub_self,map_zero]
    have hg : good (insert A S) := by
      refine ⟨?_,hs.2.insert (fun D hd _ => ⟨hzero D hd,fun x =>
        ((hs.1 _ hd).1.commute ha x).trans (hzero D hd x)⟩)⟩
      intro D hd
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact ⟨ha,hsmall⟩
      · exact hs.1 _ hd
    have hin : A ∈ S := hm.2 hg (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hpos.ne' ((ha.idem w).symm.trans (hzero A hin w))
  have hsum : HasSum (fun i => P i w) w := by
    have h : HasSum (fun i => P i w) (L w) := hasSum_bands hr hp ho w
    rwa [hfull] at h
  obtain ⟨s,hsub⟩ := (hsum.eventually (Metric.ball_mem_nhds w hε)).exists
  refine ⟨s.map (Function.Embedding.subtype (· ∈ S)),?_,?_,?_⟩
  · intro D hd
    obtain ⟨i,_,rfl⟩ := mem_map.mp hd
    exact hs.1 _ i.property
  · intro D hd Q hq hne
    obtain ⟨i,_,rfl⟩ := mem_map.mp hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    exact hs.2 i.property j.property hne
  rw [sum_map,← dist_eq_norm,dist_comm]
  exact hsub

end BL.Q3
