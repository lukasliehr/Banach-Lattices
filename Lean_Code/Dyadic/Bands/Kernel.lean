import Lean_Code.Dyadic.Bands.Masks

/-! # Killing the low coordinates by sign changes in the kernels -/

open Filter Topology MeasureTheory Finset
open scoped BL
noncomputable section

namespace BL.Q3
open Q8 Q8.Spec Q8.Spec.Space
variable {P : Spec}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    {R : Y →L[ℝ] Y}

omit [CompleteSpace Y] in
theorem kernel_sign (hw : WeakTest P.profile) (U : P.Space ≃L[ℝ] Y) (hy : Reflexive Y)
    (hR : IsBandProjection R) (hna : AtomlessOn R) {I : Cell} {x : P.Space}
    {Q : P.Space →L[ℝ] P.Space} (hK : K P.profile (cellOp P I - Q))
    (hk : ∀ B, IsBandProjection B → Q (U.symm (sign B (R (U x)))) = 0)
    (s : Finset Cell) (ε : ℝ) (hε : 0 < ε) :
    ∃ B, IsBandProjection B ∧
      test s (cellOp P I (U.symm (sign B (R (U x))))).b ≤ ε := by
  obtain ⟨B,hb,ht⟩ := signs hy hR hna (hR.idem (U x))
  let v (k : ℕ) := U.symm (sign (B k) (R (U x)))
  have hb' (k) : ‖v k‖ ≤ ‖U.symm.toContinuousLinearMap‖ * ‖R (U x)‖ :=
    (U.symm.toContinuousLinearMap.le_opNorm _).trans_eq (by rw [sign_norm (hb _)])
  have hv (f : StrongDual ℝ P.Space) : Tendsto (fun k => f (v k)) atTop (𝓝 0) :=
    ht (f.comp U.symm.toContinuousLinearMap)
  obtain ⟨k,hle⟩ := ((hw _ hK v ⟨_,hb'⟩ hv).test s |>.eventually_lt_const hε).exists
  have he : (cellOp P I - Q) (v k) = cellOp P I (v k) := by
    rw [sub_apply,show Q (v k) = 0 from hk _ (hb k),sub_zero]
  rw [Function.comp_apply,he] at hle
  exact ⟨B k,hb k,hle.le⟩

omit [TopologicalSpace.SeparableSpace Y] [CompleteSpace Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [IsOrderedAddMonoid Y] [Lattice Y] in
theorem finite_residual (U : P.Space ≃L[ℝ] Y)
    (hfd : FiniteDimensional ℝ (bandCompl R).range)
    {x : ℕ → P.Space} (hx : ∀ i, ‖x i‖ = 1) (hn : CoordNull P.profile x) :
    Tendsto (fun i => ‖bandCompl R (U (x i))‖) atTop (𝓝 0) := by
  let T := (bandCompl R).comp U.toContinuousLinearMap
  have hv (i) : T (x i) ∈ (bandCompl R).range := ⟨U (x i),rfl⟩
  exact weak_finite_null hv (‖T‖*1) (fun i => T.le_opNorm_of_le (hx i).le)
    (fun f => weak_null x ⟨1,fun i => (hx i).le⟩ hn (f.comp T))

omit [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] [PosSMulMono ℝ Y] in
theorem pasted_error (U : P.Space ≃L[ℝ] Y) {B C D : Y →L[ℝ] Y}
    (hc : IsBandProjection C) (hd : IsBandProjection D)
    (he : ∀ z, sign D (B z) = sign C (B z)) (x : P.Space) :
    ‖transport U (sign D) x - U.symm (sign C (R (U x)))‖ ≤
      ‖U.symm.toContinuousLinearMap‖ *
        (2 * ‖bandCompl B (U x)‖ + ‖bandCompl R (U x)‖) := by
  rw [transport_apply,← map_sub]
  refine (U.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _))
  rw [show sign D (U x) - sign C (R (U x)) =
    (sign D (U x) - sign C (U x)) + sign C (bandCompl R (U x)) by
      rw [bandCompl_apply,map_sub,sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans (add_le_add (pasted_bound hd hc he _) (sign_norm hc _).le)

/-- The normalized kernel vectors from the branch cannot exist. -/
theorem kernel_contradiction (hr : P.Regular) (hl : P.Local) (hc : P.Chain)
    (hw : WeakTest P.profile) (U : P.Space ≃L[ℝ] Y) (hy : Reflexive Y)
    (hR : IsBandProjection R) (hna : AtomlessOn R)
    (hfd : FiniteDimensional ℝ (bandCompl R).range)
    {I : ℕ → Cell} {x : ℕ → P.Space} {Q : ℕ → P.Space →L[ℝ] P.Space}
    (hx : ∀ i, ‖x i‖ = 1) (hs : ∀ i, cellOp P (I i) (x i) = x i)
    (hn : CoordNull P.profile x) (hK : ∀ i, K P.profile (cellOp P (I i) - Q i))
    (hk : ∀ i B, IsBandProjection B → Q i (U.symm (sign B (R (U (x i))))) = 0) :
    False := by
  obtain ⟨ψ,hψ⟩ := strictPositive_exists hy
  have hψ' : Tendsto (fun i => ψ |U (x i)|) atTop (𝓝 0) :=
    images P.profile x ⟨1,fun i => (hx i).le⟩ hn U.toContinuousLinearMap ψ hψ.1
  let d (i : ℕ) := (1/2:ℝ)^i
  have hd (i) : 0 < d i := by unfold d; positivity
  obtain ⟨g,B,hg,hB,ho,herr⟩ := localize_pos hψ hy (fun i => |U (x i)|)
    (fun _ => abs_nonneg _) hψ' d hd
  let z := x ∘ g
  let J := I ∘ g
  have hz : CoordNull P.profile z := fun c => (hn c).comp hg.tendsto_atTop
  choose m hm using fun i => P.profile.tail (z i) (d i) (hd i)
  choose C hC hcut using fun i => kernel_sign hw U hy hR hna (hK (g i)) (hk (g i))
    (cells (range (m i))) (d i) (hd i)
  obtain ⟨D,hD,he⟩ := paste hy.dedekind hB ho hC
  let T := transport U (sign D)
  have ht (w) : T (T w) = w := by
    unfold T
    rw [transport_apply U _ (transport U _ w),apply_transport,sign_involutive hD,
      U.symm_apply_apply]
  apply mask_contradiction hr hl hc (I := J) (x := z) (m := m)
    (fun i => hx _) (fun i => hs _) hz hm T ht
  have hd' : Tendsto d atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have hl' := finite_residual U hfd (x := z) (fun _ => hx _) hz
  have hlim := ((((hd'.const_mul 2).add hl').const_mul ‖U.symm.toContinuousLinearMap‖).add hd')
  simp only [mul_zero,add_zero] at hlim
  refine squeeze_zero (fun _ => test_nonneg _ _) (fun i => ?_) hlim
  let y := U.symm (sign (C i) (R (U (z i))))
  refine (test_replace _ _ (cellOp P (J i) y)).trans (add_le_add ?_ (hcut i))
  rw [← map_sub]
  refine ((cellOp_band P _).norm_le _).trans ((pasted_error (R := R) U
    (hC i) hD (he i) (z i)).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (herr i _ le_rfl).le (by norm_num)) le_rfl) (norm_nonneg _)

end BL.Q3
