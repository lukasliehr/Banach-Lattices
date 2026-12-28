import Lean_Code.Approximation.Trace.Test

/-!
# Positive compact operators as test maps

A rank-one positive test map detects negative values of the represented
operator by separating from the positive cone. The same scalar pairing,
evaluated at the identity, yields the obstruction to positive approximation.
-/

open Filter Topology Set

namespace BL

/-- Positive approximation with no a priori bound on the approximating norms. -/
def HasPositiveApproximationProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧ Monotone T ∧
      ∀ x ∈ K, ‖T x - x‖ < ε

namespace A1

/-- One compact set in the positive cone detects all positive compact operators. -/
def CompactObstruction (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ Ici (0 : X) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ S : X →L[ℝ] X, Monotone S → IsCompactOperator S → ∃ x ∈ K, δ ≤ ‖S x - x‖

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finite_rank_compact (S : X →L[ℝ] X)
    (hfin : FiniteDimensional ℝ (LinearMap.range S.toLinearMap)) :
    IsCompactOperator S := by
  let V := LinearMap.range S.toLinearMap
  let : LocallyCompactSpace V := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
  exact (isCompactOperator_of_locallyCompactSpace_dom S.rangeRestrict).clm_comp V.subtypeL

theorem CompactObstruction.not_pap [PartialOrder X] (h : CompactObstruction X) :
    ¬HasPositiveApproximationProperty X := by
  intro hap
  obtain ⟨K, hK, _, δ, hδ, ht⟩ := h
  obtain ⟨T, hfin, hp, herr⟩ := hap K hK δ hδ
  obtain ⟨x, hx, hlarge⟩ := ht T hp (finite_rank_compact T hfin)
  exact (herr x hx).not_ge hlarge

end A1

namespace A2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι κ : Type*}

namespace Representation

/-- Concatenation with the negatives on the functional side, so that
positivity of the vectors is preserved. -/
noncomputable def difference (D : Representation X ι) (E : Representation X κ) :
    Representation X (ι ⊕ κ) where
  φ := Sum.elim D.φ (fun i => -E.φ i)
  g := Sum.elim D.g E.g
  cost := by
    refine Summable.sum _ D.cost ?_
    simpa only [Function.comp_def, Sum.elim_inr, norm_neg] using E.cost

theorem pair_difference (D : Representation X ι) (E : Representation X κ)
    (S : X →L[ℝ] X) : (D.difference E).pair S = D.pair S - E.pair S := by
  unfold pair
  let F : ι ⊕ κ → ℝ := fun i =>
    (D.difference E).φ i (S ((D.difference E).g i))
  have hl : Summable (F ∘ Sum.inl) := D.summable_pair S
  have hr : Summable (F ∘ Sum.inr) := (E.summable_pair S).neg
  change (∑' i, F i) = _
  rw [Summable.tsum_sum hl hr, sub_eq_add_neg, ← tsum_neg]
  rfl

theorem trace_difference (D : Representation X ι) (E : Representation X κ) :
    (D.difference E).trace = D.trace - E.trace :=
  pair_difference D E (ContinuousLinearMap.id ℝ X)

theorem op_difference [CompleteSpace X] (D : Representation X ι) (E : Representation X κ) :
    (D.difference E).op = D.op - E.op := by
  let F : ι ⊕ κ → X →L[ℝ] X := fun i =>
    ((D.difference E).φ i).smulRight ((D.difference E).g i)
  have hl : Summable (F ∘ Sum.inl) := D.summable_op
  have he (i : κ) : F (.inr i) = -(E.φ i).smulRight (E.g i) := by
    ext x
    change (-E.φ i x) • E.g i = -(E.φ i x • E.g i)
    rw [neg_smul]
  have hr : Summable (F ∘ Sum.inr) := by
    simp only [Function.comp_def, he]
    exact E.summable_op.neg
  change (∑' i, F i) = _
  rw [Summable.tsum_sum hl hr, sub_eq_add_neg]
  simp only [he, tsum_neg]
  rfl

end Representation

variable [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Separation from the positive cone using a positive functional. -/
private theorem separate_negative {x : X} (hx : ¬0 ≤ x) :
    ∃ f : X →L[ℝ] ℝ, Monotone f ∧ f x < 0 := by
  obtain ⟨f, t, hfx, ht⟩ :=
    geometric_hahn_banach_point_closed (convex_Ici (𝕜 := ℝ) (0 : X)) isClosed_nonneg hx
  have ht0 : t < 0 := by simpa using ht 0 le_rfl
  have hf (y : X) (hy : 0 ≤ y) : 0 ≤ f y := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (t / f y)
    have hny := ht (n • y) (nsmul_nonneg hy _)
    rw [map_nsmul, nsmul_eq_mul] at hny
    exact hny.not_ge ((div_lt_iff_of_neg h).mp hn).le
  refine ⟨f, ?_, hfx.trans ht0⟩
  intro a b hab
  exact sub_nonneg.mp (by rw [← map_sub]; exact hf _ (sub_nonneg.mpr hab))

/-- Testing on positive compact maps implies positivity of the represented
operator. In fact only positive rank-one maps are needed here. -/
theorem positive_of_pair_nonneg [CompleteSpace X] (D : Representation X ι)
    (h : ∀ S : X →L[ℝ] X, Monotone S → IsCompactOperator S → 0 ≤ D.pair S) :
    Monotone D.op := by
  have hpos (x : X) (hx : 0 ≤ x) : 0 ≤ D.op x := by
    by_contra hbad
    obtain ⟨f, hf, hl⟩ := separate_negative hbad
    have hm : Monotone (f.smulRight x) :=
      fun _ _ hab => smul_le_smul_of_nonneg_right (hf hab) hx
    have hk : IsCompactOperator (f.smulRight x) :=
      (isCompactOperator_of_locallyCompactSpace_dom f).continuous_comp
        (g := fun r : ℝ => r • x) (continuous_id.smul continuous_const)
    have htest := h _ hm hk
    rw [D.pair_rankOne] at htest
    exact hl.not_ge htest
  intro a b hab
  rw [← sub_nonneg, ← map_sub]
  exact hpos _ (sub_nonneg.mpr hab)

omit [HasSolidNorm X] [IsOrderedAddMonoid X] in
theorem obstruction_of_pair_nonneg (D : Representation X ι)
    (hg : ∀ i, 0 ≤ D.g i) (htrace : D.trace < 0)
    (h : ∀ S : X →L[ℝ] X, Monotone S → IsCompactOperator S → 0 ≤ D.pair S) :
    A1.CompactObstruction X := by
  obtain ⟨K, hK, hpos, δ, hδ, ht⟩ := compact_obstruction D hg htrace
    (fun S => Monotone S ∧ IsCompactOperator S) (fun S hS => h S hS.1 hS.2)
  exact ⟨K, hK, hpos, δ, hδ, fun S hp hk => ht _ ⟨hp, hk⟩⟩

end A2
end BL
