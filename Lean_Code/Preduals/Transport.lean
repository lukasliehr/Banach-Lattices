import Lean_Code.Preduals.Selection.Estimates
import Lean_Code.Preduals.Recovery.Defs
import Lean_Code.Core.Band.Finite

/-!
# Transport along a putative isomorphism with a lattice dual

Use the same finite-array calculation for the range of band projections
and for weak-star closures. The uniform bound on the latter passes from
finite products of the input sets by weak-star closedness of dual balls.
-/

open Finset
open scoped BL Classical
noncomputable section

namespace BL.A3.Transport
open Selection

variable {D : Coordinate} {K : Type} {c : Coloring D K}

def inputs (h : D.H) (M a : ℝ) : Set D.E := {x | ‖x‖ ≤ M ∧ D.p h x ≤ a}

theorem finite_bound {s : Finset K} {h : D.H} {M a b r : ℝ}
    (hs : Allowed c s h M a b) (x : K → D.E) (hx : ∀ i ∈ s, x i ∈ inputs h M a)
    (u : K → ℝ) (hu : ∀ i, |u i| ≤ 1) (hr : 0 ≤ r)
    (he : r^8 = (s.card : ℝ)^2 * b^8 + s.card * M^8) :
    ‖∑ i ∈ s, Arrays.insert c i (u i • x i)‖ ≤ r := by
  let y := ∑ i ∈ s, Arrays.insert c i (u i • x i)
  have hy (i : K) : y.val i = if i ∈ s then u i • x i else 0 := by
    simp [y, Arrays.val_sum, Finset.sum_apply, Pi.single_apply]
  have hnorm (i : K) (hi : i ∈ s) : ‖y.val i‖ ≤ M := by
    rw [hy, if_pos hi, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans (hx i hi).1
  refine Arrays.norm_le_of_energy hr fun q => ?_
  rw [he]
  refine q.clique_bound y.val s (fun i hi => by rw [hy, if_neg hi]) hnorm ?_
  intro i hi j hj hij g hg l hl
  obtain h'|⟨rfl,h'⟩ := hs i hi j hj hij g hg
  · exact (D.p_le _ _).trans ((hnorm _ hl).trans h')
  · rw [hy, if_pos hl, D.p_smul]
    exact (mul_le_of_le_one_left (D.p_nonneg _ _) (hu l)).trans ((hx l hl).2.trans h')

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  (T : Arrays c ≃L[ℝ] StrongDual ℝ Y)

def A (i : K) : D.E →L[ℝ] StrongDual ℝ Y :=
  T.toContinuousLinearMap.comp (Arrays.insert c i).toContinuousLinearMap

def R (i j : K) : Prop := ∀ x y, DisjointVec (A T i x) (A T j y)

def Z : Family c
  | i, false, h, M, a => {x | ∃ y ∈ inputs h M a,
      ∃ P : StrongDual ℝ Y →L[ℝ] StrongDual ℝ Y, IsBandProjection P ∧ T x = P (A T i y)}
  | i, true, h, M, a => {x | StrongDual.toWeakDual (T x) ∈ closure
      ((fun y => StrongDual.toWeakDual (A T i y)) '' inputs h M a)}

def L := 1 + ‖T.symm.toContinuousLinearMap‖ +
  ‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem L_pos : 0 < L T := by unfold L; positivity

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem A_sum {s : Finset K} {h : D.H} {M a b r : ℝ}
    (hs : Allowed c s h M a b) (x : K → D.E) (hx : ∀ i ∈ s, x i ∈ inputs h M a)
    (u : K → ℝ) (hu : ∀ i, |u i| ≤ 1) (hr : 0 ≤ r)
    (he : r^8 = (s.card : ℝ)^2 * b^8 + s.card * M^8) :
    ‖∑ i ∈ s, A T i (u i • x i)‖ ≤ ‖T.toContinuousLinearMap‖ * r := by
  have hh := T.toContinuousLinearMap.le_opNorm_of_le (finite_bound hs x hx u hu hr he)
  rw [map_sum] at hh
  exact hh

theorem projected {s : Finset K} {h : D.H} {M a b r : ℝ} (hd : (s : Set K).Pairwise (R T))
    (hs : Allowed c s h M a b) (x : K → Arrays c) (hx : ∀ i ∈ s, x i ∈ Z T i false h M a)
    (u : K → ℝ) (hu : ∀ i, |u i| ≤ 1) (hr : 0 ≤ r)
    (he : r^8 = (s.card : ℝ)^2 * b^8 + s.card * M^8) :
    ‖T (∑ i ∈ s, u i • x i)‖ ≤ ‖T.toContinuousLinearMap‖ * r := by
  simp only [Z, Set.mem_ofPred] at hx
  choose! y hy P hP heq using hx
  refine le_trans (norm_le_norm_of_abs_le_abs ?_) (A_sum T hs y hy u hu hr he)
  rw [map_sum, abs_sum_of_disjoint _ _ (fun i hi j hj hij => hd hi hj hij _ _)]
  have hp (i : K) (hi : i ∈ s) : |T (u i • x i)| ≤ |A T i (u i • y i)| := by
    rw [map_smul, heq _ hi, map_smul, ← map_smul]
    exact (hP i hi).abs_le _
  rw [abs_le', ← Finset.sum_neg_distrib]
  exact ⟨sum_le_sum fun i hi => (le_abs_self _).trans (hp i hi),
    sum_le_sum fun i hi => (neg_le_abs _).trans (hp i hi)⟩

theorem weak {s : Finset K} {h : D.H} {M a b r : ℝ}
    (hs : Allowed c s h M a b) (x : K → Arrays c) (hx : ∀ i ∈ s, x i ∈ Z T i true h M a)
    (u : K → ℝ) (hu : ∀ i, |u i| ≤ 1) (hr : 0 ≤ r)
    (he : r^8 = (s.card : ℝ)^2 * b^8 + s.card * M^8) :
    ‖T (∑ i ∈ s, u i • x i)‖ ≤ ‖T.toContinuousLinearMap‖ * r := by
  let S (i : K) := (fun y => StrongDual.toWeakDual (A T i y)) '' inputs h M a
  let f (z : K → WeakDual ℝ Y) := ∑ i ∈ s, u i • z i
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).const_smul (u i)
  have hc : (fun i => StrongDual.toWeakDual (T (x i))) ∈ closure ((s : Set K).pi S) := by
    rw [closure_pi_set]
    exact hx
  have he' : (s : Set K).pi S ⊆ f ⁻¹' (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ Y) (‖T.toContinuousLinearMap‖ * r)) := by
    intro z hz
    choose! y hy heq using Set.mem_pi.mp hz
    simp only [Set.mem_preimage, mem_closedBall_zero_iff, f, map_sum]
    refine le_trans (le_of_eq (congrArg norm ?_)) (A_sum T hs y hy u hu hr he)
    refine sum_congr rfl fun i hi => ?_
    rw [← heq i hi, map_smul, map_smul]
    rfl
  have hh := closure_minimal he' ((WeakDual.isClosed_closedBall _ _).preimage hf) hc
  simp only [Set.mem_preimage, mem_closedBall_zero_iff, f, map_sum] at hh
  simp only [map_sum, map_smul] at hh ⊢
  exact hh


theorem estimates : Estimates (Z T) (R T) (L T) := by
  intro e h M a b _ _ s hd hs x hx u hu
  let d : ℝ := (s.card : ℝ)^2 * b^8 + s.card * M^8
  let r := d ^ (1 / (8:ℝ))
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hd0 _
  have he : r^8 = (s.card : ℝ)^2 * b^8 + s.card * M^8 := by
    unfold r
    rw [← Real.rpow_natCast, one_div, show ((8:ℕ) : ℝ) = 8 by norm_num,
      Real.rpow_inv_rpow hd0 (by norm_num)]
  let y := ∑ i ∈ s, u i • x i
  have hy : ‖T y‖ ≤ ‖T.toContinuousLinearMap‖ * r := by
    cases e
    · exact projected T hd hs x hx u hu hr he
    · exact weak T hs x hx u hu hr he
  have hl : ‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖ ≤ L T :=
    le_add_of_nonneg_left (by positivity)
  have hy' := T.symm.toContinuousLinearMap.le_opNorm_of_le hy
  rw [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply, ← mul_assoc] at hy'
  have hb := hy'.trans (mul_le_mul_of_nonneg_right hl hr)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 8).trans_eq (by rw [mul_pow, he])


omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem supported {i : K} {x : Arrays c} (hx : ∀ j, i ≠ j → x.val j = 0) :
    A T i (x.val i) = T x := by
  change T (Arrays.insert c i (x.val i)) = _
  congr 1
  apply Arrays.ext
  intro j
  by_cases h : i = j
  · subst j; simp
  · simp [Pi.single_eq_of_ne (Ne.symm h), hx j h]

theorem controlled {i : K} (hg : Good (Z T) (L T) i) :
    Controlled D (A T i) (L T) where
  pos := L_pos T
  lower x := by
    have h := T.symm.toContinuousLinearMap.le_opNorm (T (Arrays.insert c i x))
    rw [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply, LinearIsometry.norm_map] at h
    have hl : ‖T.symm.toContinuousLinearMap‖ ≤ L T :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  proj P hP x := by
    let z := T.symm (P (A T i x))
    have hz : T z = P (A T i x) := T.apply_symm_apply _
    have hb (h : D.H) := hg false h ‖x‖ (D.p h x) (norm_nonneg _) (D.p_nonneg _ _) z
      (show z ∈ Z T i false h ‖x‖ (D.p h x) from ⟨x, ⟨le_rfl, le_rfl⟩, P, hP, hz⟩)
    exact ⟨z.val i, (supported T (hb D.unit).1).trans hz, fun h => (hb h).2⟩
  bound h M a hM ha z hz := by
    let y := T.symm z.toStrongDual
    have hy : StrongDual.toWeakDual (T y) = z := by
      unfold y
      rw [T.apply_symm_apply]
      rfl
    have hm : y ∈ Z T i true h M a := by
      simp only [Z,Set.mem_ofPred,hy]
      exact hz
    obtain ⟨h0,h1⟩ := hg true h M a hM ha y hm
    exact ⟨y.val i, by rw [supported T h0, hy], h1⟩

end BL.A3.Transport

