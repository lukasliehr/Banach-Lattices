import Lean_Code.AM.Cubes.Defs

/-!
# Exact containment from simultaneous approximation

Extend the coordinate functionals of a basis of the requested subspace.
The sum of their rank-one corrections has norm at most one eighth,
so subtracting it from the identity gives an automorphism.
-/

open Finset Classical
noncomputable section

namespace BL.Q1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma biorthogonal (S : Submodule ℝ E) [FiniteDimensional ℝ S]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ S) :
    ∃ f : ι → E →L[ℝ] ℝ, ∀ i j, f i (b j).val = if j = i then 1 else 0 := by
  choose f hf _ using fun i => exists_extension_norm_eq S ((b.coord i).toContinuousLinearMap)
  refine ⟨f, ?_⟩
  intro i j
  rw [hf]
  change b.coord i (b j) = _
  rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]

private lemma perturb_operator {ι : Type} [Fintype ι] (w : ι → E) (f : ι → E →L[ℝ] ℝ)
    (hf : ∀ i j, f i (w j) = if j = i then 1 else 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ι → E, (∀ i, ‖w i - y i‖ < ε) →
      ∃ H : E →L[ℝ] E, ‖H‖ ≤ 1 / 8 ∧ ∀ i, (1 - H) (w i) = y i := by
  let M := ∑ i, ‖f i‖
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => norm_nonneg _)
  let ε := (1 / 8 : ℝ) / (M + 1)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε, he, ?_⟩
  intro y hy
  let H := ∑ i, (f i).smulRight (w i - y i)
  have hb : ‖H‖ ≤ 1 / 8 := by
    calc
      _ ≤ ∑ i, ‖(f i).smulRight (w i - y i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖f i‖ * ε := by
        refine sum_le_sum fun i _ => ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left (hy i).le (norm_nonneg _)
      _ = M * ε := (sum_mul _ _ _).symm
      _ ≤ (M+1) * ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = 1 / 8 := mul_div_cancel₀ _ (by positivity)
  refine ⟨H,hb,?_⟩
  intro j
  have hval : H (w j) = w j - y j := by
    unfold H
    rw [_root_.sum_apply, sum_eq_single_of_mem j (mem_univ j)]
    · simp [hf]
    · intro i _ hne
      simp [hf, hne.symm]
  change w j - H (w j) = y j
  rw [hval, sub_sub_cancel]

private lemma undo_perturbation [CompleteSpace E] (H : E →L[ℝ] E) (hH : ‖H‖ ≤ 1 / 8) :
    ∃ T : E →L[ℝ] E, (∀ x, T ((1 - H) x) = x) ∧
      ∀ x, 8 / 9 * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ 8 / 7 * ‖x‖ := by
  obtain ⟨U,hu⟩ := isUnit_one_sub_of_norm_lt_one (show ‖H‖ < 1 by linarith)
  let T : E →L[ℝ] E := ↑U⁻¹
  have hleft : T * (1-H) = 1 := by rw [← hu]; exact U.inv_mul
  have hright : (1-H) * T = 1 := by rw [← hu]; exact U.mul_inv
  refine ⟨T, fun x => DFunLike.congr_fun hleft x, ?_⟩
  intro x
  have hr : T x - H (T x) = x := DFunLike.congr_fun hright x
  have h₁ := norm_sub_le (T x) (H (T x))
  have h₂ := norm_sub_norm_le (T x) (H (T x))
  rw [hr] at h₁ h₂
  have hb := H.le_of_opNorm_le hH (T x)
  constructor <;> linarith


/-- Simultaneous approximation by cubes of distortion at most √2 yields
exact containment with distortion at most two. -/
theorem perturb [CompleteSpace E] (hE : ApproxCubes E) : LocalCubes E := by
  intro S hS
  let b := Module.finBasis ℝ S
  let w (i : Fin (Module.finrank ℝ S)) : E := (b i).val
  obtain ⟨f, hf⟩ := biorthogonal S b
  obtain ⟨ε,hε,hperturb⟩ := perturb_operator w f hf
  obtain ⟨m,R,hR,hcover⟩ := hE (univ.image w) ε hε
  choose v hv using fun i => hcover _ (mem_image_of_mem w (mem_univ i))
  obtain ⟨H,hH,hHw⟩ := hperturb (fun i => R (v i)) hv
  obtain ⟨T,hinv,hT⟩ := undo_perturbation H hH
  let Q := T.toLinearMap.comp R
  refine ⟨m,Q,8/9,by norm_num,?_,?_⟩
  · have hs : Submodule.span ℝ (Set.range b) ≤ Q.range.comap S.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_comap.mpr
      refine ⟨v i, ?_⟩
      change T (R (v i)) = w i
      rw [← hHw i, hinv]
    exact fun x hx => hs (b.mem_span ⟨x,hx⟩)
  · intro x
    obtain ⟨hl,hu⟩ := hR x
    obtain ⟨ht,ht'⟩ := hT (R x)
    refine ⟨(mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8/9)).trans ht, ?_⟩
    have hs : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hx := hu.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    change ‖T (R x)‖ ≤ _
    linarith [norm_nonneg x]

end BL.Q1
end
