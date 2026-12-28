import Lean_Code.Dyadic.Bands.Partition

/-! # Weakly null sign changes on an atomless band -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable {R : Y →L[ℝ] Y} {φ : StrongDual ℝ Y} {n : ℕ}

private def cost (f : Fin n → StrongDual ℝ Y) (y : Y) := ∑ i, f i y ^ 2
private def bound (f : Fin n → StrongDual ℝ Y) (δ : ℝ) (w : Y) :=
  ∑ i, (‖f i‖ * δ) * |f i| w

private theorem choose_direction (f : Fin n → StrongDual ℝ Y)
    {δ : ℝ} {a z : Y} (ha : 0 ≤ a) (hs : ‖a‖ ≤ δ) (ho : DisjointVec z a)
    (hz : cost f z ≤ bound f δ |z|) :
    ∃ x : Y, |x| = |z| + a ∧ cost f x ≤ bound f δ |x| := by
  have ha' : cost f a ≤ bound f δ a := by
    refine sum_le_sum fun i _ => ?_
    have h₁ := ((f i).le_opNorm a).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    rw [Real.norm_eq_abs] at h₁
    have h₂ := abs_eval_le (f i) a
    rw [abs_of_nonneg ha] at h₂
    rw [← sq_abs, sq]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have he : cost f (z+a) + cost f (z-a) = 2 * (cost f z + cost f a) := by
    unfold cost
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by rw [map_add,map_sub]; ring
  have hb : bound f δ (|z| + a) = bound f δ |z| + bound f δ a := by
    simp only [bound,map_add,mul_add,sum_add_distrib]
  by_cases h : cost f (z+a) ≤ cost f z + cost f a
  · have hx : |z+a| = |z| + a := by rw [ho.abs_add,abs_of_nonneg ha]
    exact ⟨z+a,hx,by rw [hx,hb]; exact h.trans (add_le_add hz ha')⟩
  have hx : |z-a| = |z| + a := by
    rw [sub_eq_add_neg,(ho.mono_right (abs_neg a).le).abs_add,abs_neg,abs_of_nonneg ha]
  exact ⟨z-a,hx,by rw [hx,hb]; linarith⟩

private theorem finite_directions (f : Fin n → StrongDual ℝ Y) {δ : ℝ}
    (s : Finset (Y →L[ℝ] Y)) (w : Y) (hw : 0 ≤ w)
    (hp : ∀ P ∈ s, IsBandProjection P ∧ ‖P w‖ < δ)
    (ho : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → ∀ x, P (Q x) = 0) :
    IsBandProjection (∑ P ∈ s, P) ∧
      ∃ z, |z| = (∑ P ∈ s, P) w ∧ cost f z ≤ bound f δ |z| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [sum_empty]; exact IsBandProjection.zero, 0,
      by simp, by simp [cost,bound]⟩
  | @insert P s hP ih =>
    obtain ⟨hs,z,hz,hb⟩ := ih (fun _ hm => hp _ (mem_insert_of_mem hm))
      (fun _ hu _ hv => ho _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv))
    obtain ⟨h,hh⟩ := hp P (mem_insert_self _ _)
    have hzero (x) : P ((∑ Q ∈ s, Q) x) = 0 := by
      rw [_root_.sum_apply,map_sum]
      exact sum_eq_zero fun Q hQ => ho P (mem_insert_self _ _) Q
        (mem_insert_of_mem hQ) (ne_of_mem_of_not_mem hQ hP).symm _
    have hd : DisjointVec z (P w) :=
      (h.disjoint (h.idem w) (hzero w)).symm.mono_left (hz.le.trans (le_abs_self _))
    obtain ⟨x,hx,hb'⟩ := choose_direction f (h.pos hw) hh.le hd hb
    rw [sum_insert hP]
    exact ⟨h.add hs hzero,x,by rw [hx,hz,add_apply,add_comm],hb'⟩

theorem finite_sign (hr : Q8.Reflexive Y) (hφ : StrictPositive φ)
    (hR : IsBandProjection R) (hna : AtomlessOn R) {y : Y} (hy : R y = y)
    (f : Fin n → StrongDual ℝ Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Y →L[ℝ] Y, IsBandProjection P ∧ ∀ i, |f i (sign P y)| < ε := by
  let w := |y|
  have hw : 0 ≤ w := abs_nonneg _
  let M := ∑ i, ‖f i‖ * |f i| w
  have hm : 0 ≤ M := sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (dual_nonneg_iff.mp (abs_nonneg _) _ hw)
  let δ := ε^2 / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hfix : R w = w := by unfold w; rw [hR.map_abs,hy]
  obtain ⟨s,hp,ho,hs⟩ := small_partition hr hφ hR hna hw hfix δ hδ
  obtain ⟨ha,z,hz,hb⟩ := finite_directions f s w hw hp ho
  let A := ∑ P ∈ s, P
  have hd : DisjointVec z (bandCompl A w) :=
    (ha.disjoint_parts w).mono_left (hz.le.trans (le_abs_self _))
  have hs' : ‖bandCompl A w‖ ≤ δ := by
    simpa only [bandCompl_apply,A,_root_.sum_apply] using hs.le
  obtain ⟨x,hx,hc⟩ := choose_direction f (ha.compl.pos hw) hs' hd hb
  have he : |x| = w := by rw [hx,hz,bandCompl_apply,add_sub_cancel]
  obtain ⟨P,hP,hx'⟩ := sign_of_abs_eq hr.dedekind (show |y| = |x| from he.symm)
  have hu : bound f δ |x| = δ * M := by
    rw [he]
    unfold M bound
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hu] at hc
  refine ⟨P,hP,?_⟩
  intro i
  rw [hx']
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  have hi : f i x ^ 2 ≤ cost f x :=
    single_le_sum (f := fun j => f j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  refine (hi.trans hc).trans_lt ?_
  unfold δ
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith [sq_pos_of_pos hε]

theorem signs [TopologicalSpace.SeparableSpace Y] (hr : Q8.Reflexive Y)
    (hR : IsBandProjection R) (hna : AtomlessOn R) {y : Y} (hy : R y = y) :
    ∃ P : ℕ → Y →L[ℝ] Y, (∀ n, IsBandProjection (P n)) ∧
      ∀ f : StrongDual ℝ Y, Tendsto (fun n => f (sign (P n) y)) atTop (𝓝 0) := by
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hr.separableDual
  let d := TopologicalSpace.denseSeq (StrongDual ℝ Y)
  obtain ⟨ψ,hψ⟩ := strictPositive_exists hr
  choose P hp hu using fun k : ℕ => finite_sign hr hψ hR hna hy
    (fun j : Fin k => d j.val) ((1/2 : ℝ)^k) (by positivity)
  refine ⟨P,hp,?_⟩
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq
    (StrongDual ℝ Y)) f (ε/2/(‖y‖+1)) (by positivity)
  change dist f (d i) < _ at hi
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hi
  filter_upwards [eventually_gt_atTop i,
    summable_geometric_two.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hε))] with k hk ht
  have hl := (f - d i).le_opNorm (sign (P k) y)
  rw [sub_apply,sign_norm (hp _),Real.norm_eq_abs] at hl
  have hb : |d i (sign (P k) y)| < ε/2 := (hu k ⟨i,hk⟩).trans ht
  rw [dist_zero_right,Real.norm_eq_abs]
  have h := norm_le_norm_sub_add (f (sign (P k) y)) (d i (sign (P k) y))
  simp only [Real.norm_eq_abs] at h
  exact h.trans_lt (by linarith [norm_nonneg (f - d i)])


omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] [Lattice Y] in
theorem weak_separate (x : Y) (h : ∀ f : StrongDual ℝ Y, f x = 0) : x = 0 := by
  have hi : Function.Injective (Q8.incl Y) := (NormedSpace.inclusionInDoubleDualLi ℝ).injective
  apply hi
  rw [map_zero]
  exact ContinuousLinearMap.ext h

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] [Lattice Y] in
theorem weak_finite_null {z : ℕ → Y} {V : Submodule ℝ Y} [FiniteDimensional ℝ V]
    (hv : ∀ n, z n ∈ V) (M : ℝ) (hb : ∀ n, ‖z n‖ ≤ M)
    (ht : ∀ f : StrongDual ℝ Y, Tendsto (fun n => f (z n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  obtain ⟨g,hg,hlarge⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  let x (n : ℕ) : V := ⟨z (g n),hv _⟩
  have hx (n) : x n ∈ Metric.closedBall (0:V) M :=
    Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans (hb _))
  obtain ⟨a,_,k,hk,h⟩ := (isCompact_closedBall (0:V) M).tendsto_subseq hx
  have hl : Tendsto (fun n => z (g (k n))) atTop (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp h
  have ha : a.val = 0 := weak_separate _ (fun f =>
    tendsto_nhds_unique ((f.continuous.tendsto _).comp hl) (((ht f).comp hg).comp hk.tendsto_atTop))
  rw [ha] at hl
  obtain ⟨n,hn⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hl).eventually
    (Metric.ball_mem_nhds _ hε)).exists
  exact hlarge (k n) hn

theorem atomless_infinite [TopologicalSpace.SeparableSpace Y] (hr : Q8.Reflexive Y)
    (hR : IsBandProjection R) (hna : AtomlessOn R) (hne : R ≠ 0) :
    ¬FiniteDimensional ℝ R.range := by
  intro hfd
  obtain ⟨x,hx⟩ : ∃ x, R x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨P,hp,ht⟩ := signs hr hR hna (hR.idem x)
  have hv (n) : sign (P n) (R x) ∈ R.range := ⟨sign (P n) x,(sign_commute (hp n) hR x).symm⟩
  have hl := weak_finite_null hv ‖R x‖ (fun n => (sign_norm (hp n) _).le) ht
  simp only [sign_norm (hp _)] at hl
  exact hx (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl))

end BL.Q3
