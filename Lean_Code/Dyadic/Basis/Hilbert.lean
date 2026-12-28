import Lean_Code.Dyadic.Basis.Projections

/-! # Lower square estimates in a space and its dual imply complementation -/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace BL.Q6
open BL.Q8

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev Seq := lp (fun _ : ℕ => ℝ) 2

private theorem to_hilbert (b : UnconditionalSchauderBasis ℕ ℝ X) {C : ℝ} (hc : 0 < C)
    (hb : ∀ (x : X) (s : Finset ℕ), Real.sqrt (∑ i ∈ s, (b.coord i x)^2) ≤ C * ‖x‖) :
    ∃ T : X →L[ℝ] Seq, (∀ x i, T x i = b.coord i x) ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have hn (x : X) (s : Finset ℕ) :
      ∑ i ∈ s, ‖b.coord i x‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖x‖) ^ (2 : ℝ≥0∞).toReal := by
    have hh := (Real.sqrt_le_iff.mp (hb x s)).2
    simpa [Real.norm_eq_abs] using hh
  let L : X →ₗ[ℝ] Seq := {
    toFun x := ⟨fun i => b.coord i x,memℓp_gen' (hn x)⟩
    map_add' x y := by ext i; exact map_add (b.coord i) x y
    map_smul' c x := by ext i; exact map_smul (b.coord i) c x }
  have hl (x) : ‖L x‖ ≤ C * ‖x‖ :=
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (hn x)
  exact ⟨L.mkContinuous C hl,fun _ _ => rfl,hl⟩

theorem hilbert_complemented [CompleteSpace X] (T : X →L[ℝ] H) {C : ℝ}
    (hc : 0 < C) (ht : ∀ x, ‖x‖ ≤ C * ‖T x‖) (M : Submodule ℝ X)
    (hm : IsClosed (M : Set X)) : M.ClosedComplemented := by
  let _ := hm.completeSpace_coe
  let U := T.domRestrict M
  obtain ⟨k,hk⟩ : ∃ k, AntilipschitzWith k U := antilipschitzWith_iff_exists_mul_le_norm.mpr
    ⟨C⁻¹,by positivity,fun x => (inv_mul_le_iff₀ hc).mpr (ht x.val)⟩
  have hr : IsClosed (U.range : Set H) := hk.isClosed_range U.uniformContinuous
  let _ := hr.completeSpace_coe
  have hi : Function.Injective U.rangeRestrict :=
    fun _ _ he => hk.injective (congrArg Subtype.val he)
  have he : U.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := ContinuousLinearEquiv.ofBijective U.rangeRestrict (LinearMap.ker_eq_bot.mpr hi) he
  refine ⟨e.symm.toContinuousLinearMap.comp (U.range.orthogonalProjectionOnto.comp T),?_⟩
  intro x
  change e.symm (U.range.orthogonalProjectionOnto (e x).val) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.symm_apply_apply]

theorem square_complemented [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ ℝ X)
    (B : UnconditionalSchauderBasis ℕ ℝ (Dual X)) (hB : ∀ i, B.coord i = incl X (b i))
    {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hb : ∀ (x : X) (s : Finset ℕ), Real.sqrt (∑ i ∈ s, (b.coord i x)^2) ≤ C * ‖x‖)
    (hf : ∀ (f : Dual X) (s : Finset ℕ), Real.sqrt (∑ i ∈ s, (B.coord i f)^2) ≤ D * ‖f‖)
    (M : Submodule ℝ X) (hm : IsClosed (M : Set X)) : M.ClosedComplemented := by
  obtain ⟨T,ht,_⟩ := to_hilbert b hc hb
  obtain ⟨U,hu,hun⟩ := to_hilbert B hd hf
  have he (x : X) (f : Dual X) : inner ℝ (T x) (U f) = f x := by
    rw [lp.inner_eq_tsum]
    have hx : HasSum (fun i => b.coord i x * f (b i)) (f x) := by
      simpa only [map_smul,smul_eq_mul] using (b.expansion x).mapL f
    simp only [ht,hu,hB,Real.inner_apply]
    exact hx.tsum_eq
  apply hilbert_complemented T hd _ M hm
  intro x
  obtain ⟨f,hf,hx⟩ := exists_dual_vector'' ℝ x
  have heq : inner ℝ (T x) (U f) = ‖x‖ := (he x f).trans hx
  rw [← heq,mul_comm]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm (𝕜 := ℝ) (T x) (U f)).trans
    (mul_le_mul_of_nonneg_left ((hun f).trans (mul_le_of_le_one_right hd.le hf)) (norm_nonneg _))

end BL.Q6
