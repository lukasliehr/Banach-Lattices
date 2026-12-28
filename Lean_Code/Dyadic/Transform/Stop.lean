import Lean_Code.Dyadic.Transform.Square

/-!
# Stopping on the first large dyadic average

Keep the averages of f and of its norm together. Stop both when the
second one exceeds t, and otherwise pass to the two children. This
implements the disjoint maximal-cell decomposition without choosing
representatives of any infinite stopping time.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval RealInnerProductSpace ENNReal Classical
noncomputable section

namespace BL.Q6.Transform
open Q8

theorem mean_cell {f : I → ℝ} (hf : Integrable f μI) (n : ℕ) (x : I) :
    mean n f x = cellAverage (branch x n) f := condExp_cell hf (mem_address n x)

theorem mean_integrable (n : ℕ) (f : I → ℝ) : Integrable (mean n f) μI := integrable_condExp

theorem mean_grid (n : ℕ) (f : I → ℝ) : StronglyMeasurable[gridMeas n] (mean n f) :=
  stronglyMeasurable_condExp

theorem mean_fixed {n : ℕ} {f : I → ℝ} (hm : StronglyMeasurable[gridMeas n] f)
    (hf : Integrable f μI) : mean n f = f :=
  condExp_of_stronglyMeasurable (gridMeas_le n) hm hf

theorem mean_tower {m n : ℕ} (hm : m ≤ n) {f : I → ℝ} (hf : Integrable f μI) :
    mean m (mean n f) = mean m f := by
  funext x
  rw [mean_cell (mean_integrable n f), mean_cell hf, cellAverage, cellAverage]
  exact congrArg (_ * ·) (setIntegral_condExp (gridMeas_le n) hf
    (gridMeas_mono_region (branch x m) hm))

theorem mean_norm_le {f : I → ℝ} (hf : Integrable f μI) (n : ℕ) (x : I) :
    ‖mean n f x‖ ≤ mean n (fun y => ‖f y‖) x := by
  rw [mean_cell hf, mean_cell hf.norm, cellAverage, cellAverage, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

theorem mean_zero {f : I → ℝ} (hf : Integrable f μI) (x : I) :
    mean 0 f x = ∫ y, f y ∂μI := by
  rw [mean_cell hf]
  simp [branch, cellAverage, μI]

/-- Passing to a child at most doubles the positive average. -/
theorem mean_child {f : I → ℝ} (hf : Integrable f μI) (n : ℕ) (x : I) :
    mean (n+1) (fun y => ‖f y‖) x ≤ 2 * mean n (fun y => ‖f y‖) x := by
  have he : (∫ y in region (branch x (n+1)), ‖f y‖ ∂μI) ≤
      ∫ y in region (branch x n), ‖f y‖ ∂μI := by
    refine setIntegral_mono_set hf.norm.integrableOn
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    exact Eventually.of_forall fun _ h => region_nested (Nat.le_succ n) x h
  have hm (l) : volume.real (region (branch x l)) = mesh l := region_mass _
  rw [mean_cell hf.norm, mean_cell hf.norm, cellAverage, cellAverage, hm, hm, mesh_succ,
    inv_div, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (inv_nonneg.mpr (mesh_pos _).le)) (by norm_num)

/-- A one-step update preserves all coarser averages. -/
private theorem update {n : ℕ} {q g f : I → ℝ} (t : ℝ)
    (hq : StronglyMeasurable[gridMeas n] q) (hg : StronglyMeasurable[gridMeas n] g)
    (hgi : Integrable g μI) (hf : Integrable f μI)
    (he : ∀ x, q x ≤ t → g x = mean n f x) :
    ∃ G : I → ℝ, StronglyMeasurable[gridMeas (n+1)] G ∧ Integrable G μI ∧
      (∀ x, G x = if q x ≤ t then mean (n+1) f x else g x) ∧
      ∀ i ≤ n, mean i G = mean i g := by
  let A := {x | q x ≤ t}
  have ha : MeasurableSet[gridMeas n] A := measurableSet_le hq.measurable measurable_const
  have ha' := gridMeas_mono (Nat.le_succ n) _ ha
  let G := A.piecewise (mean (n+1) f) g
  have hG : StronglyMeasurable[gridMeas (n+1)] G :=
    StronglyMeasurable.piecewise ha' (mean_grid _ _) (hg.mono (gridMeas_mono (Nat.le_succ n)))
  have hi : Integrable G μI := Integrable.piecewise (gridMeas_le n _ ha)
    (mean_integrable _ _).integrableOn hgi.integrableOn
  have hGe (x) : G x = if q x ≤ t then mean (n+1) f x else g x := by
    simp [G, A, Set.piecewise]
  have hN : mean n G = g := by
    funext x
    have hu (y : I) (hy : y ∈ region (branch x n)) : q y = q x :=
      gridMeas_const hq hy (mem_address n x)
    have hloc (v : I → ℝ) (hv : Integrable v μI) (h : EqOn G v (region (branch x n))) :
        mean n G x = mean n v x := by
      rw [mean_cell hi, mean_cell hv, cellAverage, cellAverage]
      exact congrArg (_ * ·) (setIntegral_congr_fun (region_measurable _) h)
    by_cases h : q x ≤ t
    · have h' : EqOn G (mean (n+1) f) (region (branch x n)) :=
        fun y hy => (hGe y).trans (if_pos ((hu y hy).trans_le h))
      rw [hloc _ (mean_integrable _ _) h', mean_tower (Nat.le_succ _) hf, he x h]
    · have h' : EqOn G g (region (branch x n)) :=
        fun y hy => (hGe y).trans (if_neg (fun h' => h ((hu y hy).symm.trans_le h')))
      rw [hloc _ hgi h', mean_fixed hg hgi]
  refine ⟨G, hG, hi, hGe, fun i h => ?_⟩
  exact (mean_tower h hi).symm.trans (congrArg (mean i) hN)

structure Stopped (f : I → ℝ) (t : ℝ) (n : ℕ) (g q : I → ℝ) : Prop where
  gridG : StronglyMeasurable[gridMeas n] g
  gridQ : StronglyMeasurable[gridMeas n] q
  intG : Integrable g μI
  intQ : Integrable q μI
  le : ∀ x, ‖g x‖ ≤ q x
  bound : ∀ x, q x ≤ 2*t
  mass : (∫ x, q x ∂μI) = ∫ x, ‖f x‖ ∂μI
  safe : ∀ x, q x ≤ t → q x = mean n (fun z => ‖f z‖) x ∧
    ∀ i ≤ n, mean i g x = mean i f x

theorem stop {f : I → ℝ} (hf : Integrable f μI) (t : ℝ) (ht : 0 < t)
    (hroot : (∫ x, ‖f x‖ ∂μI) ≤ t) (N : ℕ) : ∃ g q, Stopped f t N g q := by
  induction N with
  | zero =>
    refine ⟨mean 0 f, mean 0 (fun x => ‖f x‖), mean_grid _ _, mean_grid _ _,
      mean_integrable _ _, mean_integrable _ _, mean_norm_le hf 0, ?_,
      integral_condExp (gridMeas_le 0), ?_⟩
    · intro x
      rw [mean_zero hf.norm]
      linarith
    · intro x _
      exact ⟨rfl, fun i hi => congrFun (mean_tower hi hf) x⟩
  | succ n ih =>
    obtain ⟨g,q,h⟩ := ih
    obtain ⟨G,hG,iG,eG,uG⟩ := update t h.gridQ h.gridG h.intG hf
      (fun x hx => (congrFun (mean_fixed h.gridG h.intG).symm x).trans ((h.safe x hx).2 n le_rfl))
    obtain ⟨Q,hQ,iQ,eQ,uQ⟩ := update t h.gridQ h.gridQ h.intQ hf.norm
      (fun x hx => (h.safe x hx).1)
    refine ⟨G,Q,hG,hQ,iG,iQ,?_,?_,?_,?_⟩
    · intro x
      rw [eG,eQ]
      split
      · exact mean_norm_le hf _ _
      · exact h.le x
    · intro x
      rw [eQ]
      split_ifs with hx
      · exact (mean_child hf n x).trans (mul_le_mul_of_nonneg_left
          (((h.safe x hx).1).symm.trans_le hx) (by norm_num))
      · exact h.bound x
    · have he := congrFun (uQ 0 (Nat.zero_le n)) (0 : I)
      rwa [mean_zero iQ, mean_zero h.intQ, h.mass] at he
    · intro x hx
      have hy : q x ≤ t := by
        by_contra hy
        rw [eQ, if_neg hy] at hx
        exact hy hx
      refine ⟨(eQ x).trans (if_pos hy), fun i hi => ?_⟩
      rcases (Nat.le_succ_iff.mp hi) with hi | rfl
      · rw [uG i hi]
        exact (h.safe x hy).2 i hi
      · rw [mean_fixed hG iG, eG, if_pos hy]

end BL.Q6.Transform
