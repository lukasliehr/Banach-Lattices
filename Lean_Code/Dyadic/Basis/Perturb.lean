import Lean_Code.Core.Order

/-! # Small perturbations of a complemented sequence -/

open Filter Topology
noncomputable section

namespace BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A summable majorant for the weighted perturbations with total less
than one suffices. The resulting vectors remain nonzero. -/
theorem perturb (x y : ℕ → X) (f : ℕ → X →L[ℝ] ℝ)
    (hdiag : ∀ i, f i (x i) = 1) (hoff : ∀ i j, i ≠ j → f i (x j) = 0)
    (P : X →L[ℝ] X) (hfix : ∀ i, P (x i) = x i)
    (hspan : ∀ z, P z ∈ (Submodule.span ℝ (Set.range x)).topologicalClosure)
    {ε : ℕ → ℝ} (he : Summable ε) (hlt : ∑' i, ε i < 1)
    (hb : ∀ i, ‖f i‖ * ‖x i - y i‖ ≤ ε i) :
    (∀ i, y i ≠ 0) ∧ ∃ Q : X →L[ℝ] X, (∀ i, Q (y i) = y i) ∧
      ∀ z, Q z ∈ (Submodule.span ℝ (Set.range y)).topologicalClosure := by
  let L := fun i => (f i).smulRight (x i - y i)
  have hl (i) : ‖L i‖ ≤ ε i := by
    unfold L
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact hb i
  have hs : Summable (fun i => ‖L i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hl he
  let R := ∑' i, L i
  have hr : ‖R‖ < 1 := (norm_tsum_le_tsum_norm hs).trans_lt ((hs.tsum_le_tsum hl he).trans_lt hlt)
  obtain ⟨U,hu⟩ := isUnit_one_sub_of_norm_lt_one hr
  let T : X →L[ℝ] X := ↑U
  let V : X →L[ℝ] X := ↑U⁻¹
  have hleft (z) : V (T z) = z := DFunLike.congr_fun U.inv_mul z
  have hm (i) : T (x i) = y i := by
    have hz : ∀ j, j ≠ i → L j (x i) = 0 := by
      intro j hj
      simp only [L,ContinuousLinearMap.smulRight_apply,hoff j i hj,zero_smul]
    have hsum : HasSum (fun j => L j (x i)) (R (x i)) :=
      hs.of_norm.hasSum.mapL (ContinuousLinearMap.apply ℝ X (x i))
    have hvalue := hsum.unique (hasSum_single i hz)
    unfold T
    rw [hu]
    change x i - R (x i) = y i
    rw [hvalue]
    simp only [L,ContinuousLinearMap.smulRight_apply,hdiag,one_smul,sub_sub_cancel]
  let M := (Submodule.span ℝ (Set.range y)).topologicalClosure
  have hmap : Submodule.span ℝ (Set.range x) ≤ M.comap T.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change T (x i) ∈ M
    rw [hm]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨?_,T.comp (P.comp V),?_,?_⟩
  · intro i hi
    have hz := hleft (x i)
    rw [hm,hi,map_zero] at hz
    have hh := hdiag i
    rw [← hz,map_zero] at hh
    exact zero_ne_one hh
  · intro i
    change T (P (V (y i))) = y i
    rw [← hm,hleft,hfix]
  · intro z
    exact (Submodule.span ℝ (Set.range x)).topologicalClosure_minimal hmap
      ((Submodule.span ℝ _).isClosed_topologicalClosure.preimage T.continuous) (hspan (V z))

end BL.Q8
