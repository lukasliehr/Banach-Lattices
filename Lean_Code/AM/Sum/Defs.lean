import Mathlib

/-! # The real c₀ sum of a sequence of normed spaces -/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace BL.Q1

variable (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]

/-- The subspace of the bounded product on which coordinate norms vanish. -/
def c0Submodule : Submodule ℝ (lp E ∞) where
  carrier := {x | Tendsto (fun n => ‖x n‖) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun n => ‖(0 : E n)‖) atTop (𝓝 0)
    simp
  add_mem' := by
    intro x y hx hy
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le (x n) (y n)) ?_
    have h := Tendsto.add hx hy
    rwa [zero_add] at h
  smul_mem' := by
    intro r x hx
    change Tendsto (fun n => ‖r • x n‖) atTop (𝓝 0)
    simp_rw [norm_smul]
    simpa only [mul_zero] using Tendsto.const_mul ‖r‖ hx

abbrev C0 := ↥(c0Submodule E)

namespace C0

theorem closed : IsClosed (c0Submodule E : Set (lp E ∞)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun n => ‖x n‖) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  change Tendsto (fun n => ‖y n‖) atTop (𝓝 0) at hy
  rw [dist_eq_norm] at hxy
  filter_upwards [hy.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have he : ‖x n - y n‖ < ε / 2 :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n).trans_lt hxy
  exact (norm_le_norm_sub_add (x n) (y n)).trans_lt (by linarith)

instance complete [∀ n, CompleteSpace (E n)] : CompleteSpace (C0 E) :=
  IsClosed.completeSpace_coe (hs := closed E)

def proj (n : ℕ) : C0 E →L[ℝ] E n :=
  (lp.evalCLM ℝ E ∞ n).comp (c0Submodule E).subtypeL

theorem norm_proj_le (n : ℕ) (x : C0 E) : ‖proj E n x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n

theorem norm_le_iff (x : C0 E) (r : ℝ) :
    ‖x‖ ≤ r ↔ ∀ n, ‖proj E n x‖ ≤ r :=
  ⟨fun h n => (norm_proj_le E n x).trans h, fun h => lp.norm_le_of_forall_le' r h⟩

theorem tendsto (x : C0 E) : Tendsto (fun n => ‖proj E n x‖) atTop (𝓝 0) :=
  x.property

theorem ext {x y : C0 E} (h : ∀ n, proj E n x = proj E n y) : x = y :=
  Subtype.ext (lp.ext (funext h))

omit [∀ n, NormedSpace ℝ (E n)] in
private theorem vanishes_of_finite (x : ∀ n, E n) (s : Finset ℕ) (h : ∀ n ∉ s, x n = 0) :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rw [← Nat.cofinite_eq_atTop]
  apply eventually_cofinite.mpr
  apply s.finite_toSet.subset
  intro n hn
  by_contra he
  exact hn (by simp [h n he])

def mkFinite (x : ∀ n, E n) (s : Finset ℕ) (h : ∀ n ∉ s, x n = 0) : C0 E :=
  ⟨⟨x, (memℓp_zero (f := x) (s.finite_toSet.subset (fun n hn =>
    by_contra fun he => hn (h n he)))).of_exponent_ge le_top⟩, vanishes_of_finite E x s h⟩

@[simp] theorem proj_mkFinite (x : ∀ n, E n) (s : Finset ℕ) (h : ∀ n ∉ s, x n = 0)
    (n : ℕ) : proj E n (mkFinite E x s h) = x n := rfl

def incl (n : ℕ) : E n →L[ℝ] C0 E :=
  (lp.singleContinuousLinearMap ℝ E ∞ n).codRestrict (c0Submodule E) fun x =>
    vanishes_of_finite E (lp.single ∞ n x) {n}
      (fun m h => lp.single_apply_ne ∞ n x (by simpa using h))

@[simp] theorem proj_incl (n : ℕ) (x : E n) : proj E n (incl E n x) = x :=
  lp.single_apply_self ∞ n x

@[simp] theorem proj_incl_ne {m n : ℕ} (h : m ≠ n) (x : E n) :
    proj E m (incl E n x) = 0 := lp.single_apply_ne ∞ n x h

@[simp] theorem norm_incl_apply (n : ℕ) (x : E n) : ‖incl E n x‖ = ‖x‖ :=
  lp.norm_single ENNReal.zero_lt_top n x

theorem norm_proj (n : ℕ) : ‖proj E n‖ ≤ 1 := by
  apply (proj E n).opNorm_le_bound zero_le_one
  intro x
  simpa only [one_mul] using norm_proj_le E n x

theorem norm_incl (n : ℕ) : ‖incl E n‖ ≤ 1 := by
  apply (incl E n).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, norm_incl_apply]

@[simp] theorem proj_comp_incl (n : ℕ) :
    (proj E n).comp (incl E n) = ContinuousLinearMap.id ℝ (E n) :=
  ContinuousLinearMap.ext (proj_incl E n)

/-- For coordinatewise dense linear subspaces the corresponding finite
families are norm dense in the c₀ sum. -/
theorem dense_finite (D : ∀ n, Submodule ℝ (E n))
    (hd : ∀ n, Dense (D n : Set (E n))) :
    Dense {x : C0 E | (∃ s : Finset ℕ, ∀ n ∉ s, proj E n x = 0) ∧
      ∀ n, proj E n x ∈ D n} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto E x).eventually (gt_mem_nhds (half_pos hε)))
  choose y hy hdist using fun n =>
    Metric.mem_closure_iff.mp (hd n (proj E n x)) (ε / 2) (half_pos hε)
  let z : ∀ n, E n := fun n => if n < N then y n else 0
  have hz : ∀ n ∉ Finset.range N, z n = 0 := by
    intro n hn
    exact if_neg (mt Finset.mem_range.mpr hn)
  refine ⟨mkFinite E z (Finset.range N) hz, ⟨⟨_, hz⟩, ?_⟩, ?_⟩
  · intro n
    rw [proj_mkFinite]
    unfold z
    split
    · exact hy _
    · exact (D _).zero_mem
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt ((norm_le_iff E _ _).mpr ?_) (half_lt_self hε)
    intro n
    rw [map_sub, proj_mkFinite]
    unfold z
    split
    · exact (dist_eq_norm _ _).ge.trans (hdist n).le
    · next hn =>
        rw [sub_zero]
        exact (hN n (not_lt.mp hn)).le

end C0

/-- Controlled factors at the constants used for Q1. -/
def Controlled (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ (T : X →L[ℝ] Y) (R : Y →L[ℝ] X), ‖T‖ ≤ Real.sqrt 2 ∧ ‖R‖ ≤ 1 ∧ ∀ x, R (T x) = x

def Factors (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
    (_ : Lattice Y) (_ : IsOrderedAddMonoid Y) (_ : PosSMulMono ℝ Y) (_ : HasSolidNorm Y),
    Controlled X Y

end BL.Q1
