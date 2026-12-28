import Lean_Code.Dyadic.Bands.Signs

/-! # A nonzero central operator is boundedly invertible on a subband -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable {e : Y} {A R : Y →L[ℝ] Y}

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] in
theorem IsCentral.comp {B : Y →L[ℝ] Y} (h : IsCentral A) (g : IsCentral B) :
    IsCentral (A.comp B) := by
  intro P hp x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h P hp,g P hp]

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] in
theorem IsCentral.neg (h : IsCentral A) : IsCentral (-A) := by
  intro P hp x
  rw [neg_apply,neg_apply,map_neg,h _ hp]

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] in
theorem IsCentral.sub {B : Y →L[ℝ] Y} (h : IsCentral A) (g : IsCentral B) :
    IsCentral (A-B) := by
  intro P hp x
  rw [sub_apply,sub_apply,map_sub,h P hp,g P hp]

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] in
theorem IsCentral.smul (h : IsCentral A) (r : ℝ) : IsCentral (r • A) := by
  intro P hp x
  rw [smul_apply,smul_apply,map_smul,h P hp]

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem central_of_band (h : IsBandProjection R) : IsCentral R :=
  fun _ hp x => hp.commute h x

theorem IsCentral.pos (h : IsCentral A) (hr : Q8.Reflexive Y) (he : WeakUnit e)
    (ha : 0 ≤ A e) {x : Y} (hx : 0 ≤ x) : 0 ≤ A x := by
  have hc : IsClosed {u | 0 ≤ A u} := isClosed_le continuous_const A.continuous
  have hu {u w : Y} (hu : 0 ≤ u) (huw : u ≤ w) (hw : 0 ≤ A w) : 0 ≤ A u := by
    refine hc.closure_subset (Metric.mem_closure_iff.mpr ?_)
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖w‖ / ε)
    have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    obtain ⟨Q,hQ,_,_,_,h₁,h₂⟩ := bandSteps hr.dedekind hu huw n (Nat.cast_pos.mp hn')
    refine ⟨∑ k ∈ range n, ((k : ℝ) / n) • Q k w, ?_, ?_⟩
    · change 0 ≤ A _
      rw [map_sum]
      apply sum_nonneg
      intro k _
      rw [map_smul,← h _ (hQ k)]
      exact smul_nonneg (by positivity) ((hQ k).pos hw)
    rw [dist_eq_norm]
    have hb := norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg h₁).le.trans (h₂.trans (le_abs_self _)))
    apply hb.trans_lt
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), inv_mul_lt_iff₀ hn']
    exact (div_lt_iff₀ hε).mp hn
  apply hc.mem_of_tendsto (he.truncations hr hx)
  filter_upwards with n
  exact hu (le_inf hx (nsmul_nonneg he.1 n)) inf_le_right
    (by rw [map_nsmul]; exact nsmul_nonneg ha _)

/-- Test an operator norm bound on a single weak unit. -/
theorem IsCentral.bound (h : IsCentral A) (hr : Q8.Reflexive Y) (he : WeakUnit e)
    {c : ℝ} (hc : 0 ≤ c) (hb : |A e| ≤ c • e) : ‖A‖ ≤ c := by
  have h₀ : IsCentral (c • ContinuousLinearMap.id ℝ Y) :=
    (central_of_band IsBandProjection.id).smul _
  have hu {x : Y} (hx : 0 ≤ x) : |A x| ≤ c • x := by
    apply abs_le'.mpr
    exact ⟨sub_nonneg.mp ((h₀.sub h).pos hr he (sub_nonneg.mpr
      ((le_abs_self _).trans hb)) hx),sub_nonneg.mp ((h₀.sub h.neg).pos hr he
      (sub_nonneg.mpr ((neg_le_abs _).trans hb)) hx)⟩
  apply A.opNorm_le_bound hc
  intro x
  have hsign : A |x| = sign (principalProj hr.dedekind x⁺) (A x) := by
    rw [← sign_to_abs hr.dedekind x,sign_apply,sign_apply,map_sub,map_sub,
      h _ (principalProj_is _ _)]
  have he' := hu (abs_nonneg x)
  rw [hsign,sign_abs (principalProj_is _ _)] at he'
  have hn := norm_le_norm_of_abs_le_abs (he'.trans (le_abs_self _))
  rwa [norm_smul,Real.norm_of_nonneg hc,norm_abs_eq_norm] at hn

private theorem central_piece [CompleteSpace Y] (hr : Q8.Reflexive Y)
    (he : WeakUnit e) (hR : IsBandProjection R) (hA : IsCentral A)
    (hn : ¬ A (R e) ≤ 0) :
    ∃ B V : Y →L[ℝ] Y, IsBandProjection B ∧ B ≠ 0 ∧
      (∀ x, R (B x) = B x) ∧ B = V.comp A ∧ B = A.comp V := by
  let c := ‖A‖ + 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨a,ha,hac,hn'⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ c ∧ ¬ A (R e) ≤ a • R e := by
    by_contra! h
    apply hn
    have hu := (show Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat).smul (tendsto_const_nhds (x := R e))
    rw [zero_smul] at hu
    apply ge_of_tendsto hu
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)] with n hn
    exact h _ (by positivity) hn.le
  let d := A (R e) - a • R e
  let B := principalProj hr.dedekind d⁺
  have hb : IsBandProjection B := principalProj_is _ _
  have hd : d⁺ ≠ 0 := fun h => hn' (sub_nonpos.mp (posPart_eq_zero.mp h))
  have hne : B ≠ 0 := fun h => hd ((principalProj_self hr.dedekind d⁺).symm.trans
    (DFunLike.congr_fun h d⁺))
  have hmem : d ∈ bandRange R := by
    apply (hR.mem_range_iff d).mpr
    unfold d
    rw [map_sub,map_smul,hA _ hR,hR.idem]
  have hsub : bandRange B ≤ bandRange R := by
    rw [show bandRange B = principalBand d⁺ from principalProj_range _ _]
    exact bandGenerated_le hr.dedekind hR.range_band
      (Set.singleton_subset_iff.mpr (hR.range_ideal.posPart_mem hmem))
  have hnested := (hb.range_le_iff hR).mp hsub
  have hlow : a • B e ≤ B (A e) := by
    have hx : 0 ≤ B d := (posPart_nonneg d).trans_eq (principalProj_posPart _ _).symm
    rw [show d = _ from rfl,map_sub,map_smul,← hA _ hR,hb.commute hR,
      hb.commute hR,hnested,hnested] at hx
    exact sub_nonneg.mp hx
  have hhigh : B (A e) ≤ c • B e := by
    rw [hA _ hb]
    have h := (le_abs_self _).trans (center_bound hr.dedekind A hA (B e))
    rw [abs_of_nonneg (hb.pos he.1)] at h
    exact h.trans (smul_le_smul_of_nonneg_right (by unfold c; linarith) (hb.pos he.1))
  let C := B - c⁻¹ • (B.comp A)
  have hc' : IsCentral C :=
    (central_of_band hb).sub (((central_of_band hb).comp hA).smul _)
  have hc₀ : 0 ≤ C e := by
    change 0 ≤ B e - c⁻¹ • B (A e)
    rw [sub_nonneg]
    simpa only [inv_smul_smul₀ hc.ne'] using
      smul_le_smul_of_nonneg_left hhigh (inv_nonneg.mpr hc.le)
  have hp : 0 ≤ 1 - c⁻¹ * a := sub_nonneg.mpr ((inv_mul_le_iff₀ hc).mpr (by simpa using hac))
  have hc₁ : |C e| ≤ (1 - c⁻¹ * a) • e := by
    rw [abs_of_nonneg hc₀]
    apply le_trans _ (smul_le_smul_of_nonneg_left (hb.le he.1) hp)
    rw [sub_smul,one_smul,mul_smul]
    exact sub_le_sub_left (smul_le_smul_of_nonneg_left hlow (inv_nonneg.mpr hc.le)) _
  have hc₂ : ‖C‖ < 1 := (hc'.bound hr he hp hc₁).trans_lt
    (sub_lt_self _ (mul_pos (inv_pos.mpr hc) ha))
  obtain ⟨W,hw⟩ := isUnit_one_sub_of_norm_lt_one hc₂
  let V : Y →L[ℝ] Y := ↑W⁻¹
  have hw' (x : Y) : V ((1-C) x) = x := hw ▸ DFunLike.congr_fun W.inv_mul x
  have hw'' (x : Y) : (1-C) (V x) = x := hw ▸ DFunLike.congr_fun W.mul_inv x
  have hcA (x) : (1-C) (A x) = A ((1-C) x) := by
    change A x - (B (A x) - c⁻¹ • B (A (A x))) = A (x - (B x - c⁻¹ • B (A x)))
    simp only [map_sub,map_smul,hA _ hb]
  have hvA (x) : A (V x) = V (A x) :=
    (hw' (A (V x))).symm.trans (by rw [hcA,hw''])
  have hleft (x) : B x = V (c⁻¹ • B (A x)) := by
    have he' : (1-C) (B x) = c⁻¹ • B (A x) := by
      change B x - (B (B x) - c⁻¹ • B (A (B x))) = _
      rw [← hA _ hb,hb.idem,hb.idem,sub_sub_cancel]
    exact ((congrArg V he').symm.trans (hw' _)).symm
  refine ⟨B,V.comp (c⁻¹ • B),hb,hne,hnested,ContinuousLinearMap.ext hleft,?_⟩
  ext x
  change B x = A (V (c⁻¹ • B x))
  rw [hvA,map_smul,← hA _ hb,hleft x]

/-- On a nonzero subband a central operator admits a two-sided inverse,
extended to the whole space by zero on the complement. -/
theorem central_inverse [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    (hr : Q8.Reflexive Y) (hR : IsBandProjection R) (hA : IsCentral A)
    (hn : ∃ x, A (R x) ≠ 0) :
    ∃ B V : Y →L[ℝ] Y, IsBandProjection B ∧ B ≠ 0 ∧
      (∀ x, R (B x) = B x) ∧ B = V.comp A ∧ B = A.comp V := by
  obtain ⟨e,he⟩ := weakUnit_exists Y
  have hn' : A (R e) ≠ 0 := by
    intro hz
    have hu := (hA.comp (central_of_band hR)).bound hr he (le_refl (0:ℝ))
      (by rw [ContinuousLinearMap.comp_apply,hz,abs_zero,zero_smul])
    obtain ⟨x,hx⟩ := hn
    exact hx (DFunLike.congr_fun (norm_le_zero_iff.mp hu) x)
  by_cases h : A (R e) ≤ 0
  · have hn'' : ¬ (-A) (R e) ≤ 0 := by
      rw [neg_apply,neg_nonpos]
      exact fun hp => hn' (le_antisymm h hp)
    obtain ⟨B,V,hb,hne,hsub,hleft,hright⟩ := central_piece hr he hR hA.neg hn''
    refine ⟨B,-V,hb,hne,hsub,?_,?_⟩
    · simpa only [ContinuousLinearMap.comp_neg,ContinuousLinearMap.neg_comp] using hleft
    · simpa only [ContinuousLinearMap.comp_neg,ContinuousLinearMap.neg_comp] using hright
  exact central_piece hr he hR hA h

/-- The factorization used for the inessential operator argument. -/
theorem center [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    (hr : Q8.Reflexive Y) (hR : IsBandProjection R) (hA : IsCentral A)
    (hn : ∃ x, A (R x) ≠ 0) :
    ∃ B V : Y →L[ℝ] Y, IsBandProjection B ∧ B ≠ 0 ∧
      (∀ x, R (B x) = B x) ∧ B = V.comp A := by
  obtain ⟨B,V,hb,hne,hsub,hv,_⟩ := central_inverse hr hR hA hn
  exact ⟨B,V,hb,hne,hsub,hv⟩

end BL.Q3
