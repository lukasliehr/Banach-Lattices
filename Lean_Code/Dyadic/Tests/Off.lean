import Lean_Code.Dyadic.Tests.Replace

/-! # The test class, compact maps and off-diagonal operators -/

open Filter Topology
noncomputable section
namespace BL.Q3
open BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {P : Profile X}

theorem TestSeq.weak {x : ℕ → X} (h : TestSeq P x) (f : X →L[ℝ] ℝ) :
    Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact images P x h.bounded h.null f (ContinuousLinearMap.id ℝ ℝ) (fun _ _ h => h)

theorem K.of_compact {T : X →L[ℝ] X} (h : IsCompactOperator T) : K P T := by
  intro x hx
  obtain ⟨B,hb⟩ := hx.bounded
  obtain ⟨C,hC,hsub⟩ := h.image_closedBall_subset_compact (f := T.toLinearMap) B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  obtain ⟨g,hg,hlarge⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  have hc : ∀ i, T (x (g i)) ∈ C := by
    intro i
    exact hsub ⟨x (g i),by simpa using hb (g i),rfl⟩
  obtain ⟨z,_,q,hq,hlim⟩ := hC.tendsto_subseq hc
  obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ z
  have ht := ((hx.weak (f.comp T)).comp hg).comp hq.tendsto_atTop
  have hzero : f z = 0 := tendsto_nhds_unique ((f.continuous.tendsto z).comp hlim) ht
  have hle : ε ≤ ‖z‖ := by
    apply ge_of_tendsto hlim.norm
    exact Eventually.of_forall fun i => by simpa using hlarge (q i)
  have hz : ‖z‖ = 0 := hf.symm.trans hzero
  exact hε.not_ge (hle.trans hz.le)

theorem K.of_finite_rank {T : X →L[ℝ] X} (h : FiniteDimensional ℝ T.range) : K P T := by
  let _ := h
  have hc : IsCompactOperator T.rangeRestrict :=
    isCompactOperator_of_locallyCompactSpace_dom T.rangeRestrict
  exact K.of_compact (hc.clm_comp T.range.subtypeL)

/-- The two projected sequences can have disjoint masks after deleting the
negligible cells. This property is symmetric. -/
def Splits (P : Profile X) (R S : X →L[ℝ] X) : Prop :=
  ∀ x y : ℕ → X, (∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) → (∃ C : ℝ, ∀ i, ‖y i‖ ≤ C) →
    CoordNull P x → CoordNull P y →
      ∃ A B, SmallOutside P (R ∘ x) A ∧ SmallOutside P (S ∘ y) B ∧
        ∀ i, Disjoint (A i) (B i)

theorem Splits.symm {R S : X →L[ℝ] X} (h : Splits P R S) : Splits P S R := by
  intro x y hx hy hx' hy'
  obtain ⟨A,B,hA,hB,hd⟩ := h y x hy hx hy' hx'
  exact ⟨B,A,hB,hA,fun i => (hd i).symm⟩

private theorem image_bounded (T : X →L[ℝ] X) (x : ℕ → X)
    (h : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) : ∃ M : ℝ, ∀ i, ‖(T ∘ x) i‖ ≤ M := by
  obtain ⟨C,hC⟩ := h
  exact ⟨‖T‖*C,fun i => (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))⟩

private theorem compare_image (T : X →L[ℝ] X) (x : ℕ → X) : Compare (T ∘ x) x := by
  refine ⟨‖T‖,norm_nonneg _,?_⟩
  intro s c
  simpa only [map_sum,map_smul,Function.comp_apply] using
    T.le_opNorm (∑ i ∈ s, c i • x i)

theorem offDiagonal (P : Profile X) (hP : StableNull P) (R S T : X →L[ℝ] X)
    (hR : ∀ x c, P.b (R x) c ≤ P.b x c) (hs : Splits P R S) :
    K P (S.comp (T.comp R)) := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  obtain ⟨g,hg,hlarge⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  let u := x ∘ g
  let z := R ∘ u
  let w := T ∘ z
  let y := S ∘ w
  have hu : TestSeq P u := hx.subseq hg
  have hz : TestSeq P z := hu.mono fun i c => hR _ _
  have hw : CoordNull P w := hP T z hz.bounded hz.null
  have hw' := image_bounded T z hz.bounded
  have hy : CoordNull P y := hP S w hw' hw
  obtain ⟨A,B,hA,hB,hdis⟩ := hs u w hu.bounded hw' hu.null hw
  have hεy (i : ℕ) : ε ≤ ‖y i‖ := by
    have hu := hlarge i
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hu
    exact hu
  obtain ⟨M,hM⟩ := hz.bounded
  obtain ⟨N,hN⟩ := image_bounded S w hw'
  have hsemi : Semi z := by
    refine ⟨ε/(‖S.comp T‖+1), M, by positivity, fun i => ⟨?_,hM i⟩⟩
    rw [div_le_iff₀ (by positivity)]
    exact (hεy i).trans (((S.comp T).le_opNorm (z i)).trans
      (by linarith [norm_nonneg (z i)]))
  exact test_separated P z y A B hsemi ⟨ε,N,hε,fun i => ⟨hεy i,hN i⟩⟩
    hz hy hA hB hdis (compare_image (S.comp T) z)

theorem commutator (P : Profile X) (hP : StableNull P) (R T : X →L[ℝ] X)
    (hR : ∀ x c, P.b (R x) c ≤ P.b x c)
    (hS : ∀ x c, P.b (x - R x) c ≤ P.b x c)
    (hs : Splits P R (ContinuousLinearMap.id ℝ X - R)) :
    K P (R.comp T - T.comp R) := by
  let S := ContinuousLinearMap.id ℝ X - R
  have he : R.comp T - T.comp R = R.comp (T.comp S) - S.comp (T.comp R) := by
    ext x
    change R (T x) - T (R x) = R (T (x-R x)) - (T (R x) - R (T (R x)))
    rw [map_sub,map_sub]
    abel
  rw [he]
  exact (offDiagonal P hP S R T hS hs.symm).sub (offDiagonal P hP R S T hR hs)

end BL.Q3
end
