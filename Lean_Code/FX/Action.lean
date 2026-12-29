import Lean_Code.FX.Complete

/-! # Homeomorphic pullback and the simultaneous tail estimate -/

open Filter Topology TopologicalSpace Set
noncomputable section
namespace BL.FX
open Borel

abbrev Action := Ω ≃ₜ Ω

theorem action_res (h : Action) : Tendsto h res res := h.residual_map_eq.le

namespace X

def pull (h : Action) (x : X) : X :=
  ofG (x.val.compTendsto h (action_res h)) (by
    rw [← mk_rep x]
    change mk (x.rep ∘ h) ∈ Borel.sub
    refine ⟨⟨_,x.meas_rep.comp h.continuous.measurable,rfl⟩, ‖x‖, ?_⟩
    rw [mk_abs]
    exact mk_le.mpr ((action_res h).eventually (norm_rep.mp (le_refl ‖x‖))))

theorem val_pull (h : Action) (x : X) : (pull h x).val =
    x.val.compTendsto h (action_res h) := rfl

theorem pull_mk (h : Action) {x : X} {f : Ω → ℝ} (hx : x.val = mk f) :
    (pull h x).val = mk (f ∘ h) := by
  rw [val_pull,hx]
  rfl

theorem pull_rep (h : Action) (x : X) : (pull h x).val = mk (x.rep ∘ h) :=
  pull_mk h x.mk_rep.symm

@[simp] theorem pull_refl (x : X) : pull (Homeomorph.refl Ω) x = x := by
  ext
  rw [pull_rep, ← mk_rep x]
  rfl

@[simp] theorem pull_inv (h : Action) (x : X) : pull h.symm (pull h x) = x := by
  apply ext
  rw [pull_mk h.symm (pull_rep h x),← mk_rep x]
  simp [Function.comp_def]

@[simp] theorem pull_inv' (h : Action) (x : X) : pull h (pull h.symm x) = x :=
  pull_inv h.symm x

@[simp] theorem pull_zero (h : Action) : pull h 0 = 0 := rfl
@[simp] theorem pull_unit (h : Action) : pull h unit = unit := rfl

@[simp] theorem pull_add (h : Action) (x y : X) : pull h (x + y) = pull h x + pull h y := by
  apply ext
  rw [val_pull,val_add,val_add,pull_rep,pull_rep,← mk_rep x,← mk_rep y]
  rfl

@[simp] theorem pull_smul (h : Action) (c : ℝ) (x : X) : pull h (c • x) = c • pull h x := by
  apply ext
  rw [val_pull,val_smul,val_smul,pull_rep,← mk_rep x]
  rfl

@[simp] theorem pull_abs (h : Action) (x : X) : pull h |x| = |pull h x| := by
  apply ext
  rw [val_pull,val_abs,val_abs,pull_rep,← mk_rep x]
  rfl

@[simp] theorem pull_neg (h : Action) (x : X) : pull h (-x) = -pull h x := by
  simpa only [neg_one_smul] using pull_smul h (-1) x

theorem pull_mono (h : Action) : Monotone (pull h) := by
  intro x y he
  rw [le_iff,pull_rep,pull_rep,mk_le]
  exact (action_res h).eventually (le_rep.mp he)

theorem pull_norm_le (h : Action) (x : X) : ‖pull h x‖ ≤ ‖x‖ := by
  rw [norm_le, ← pull_abs]
  simpa only [pull_smul,pull_unit] using pull_mono h x.bound

theorem pull_lub (h : Action) {I : Type} {x : I → X} {y : X}
    (hy : IsLUB (range x) y) : IsLUB (range fun i => pull h (x i)) (pull h y) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact pull_mono h (hy.1 (mem_range_self i))
  · intro z hz
    have hu : y ≤ pull h.symm z := by
      apply hy.2
      rintro _ ⟨i,rfl⟩
      simpa only [pull_inv] using pull_mono h.symm (hz (mem_range_self i))
    simpa only [pull_inv'] using pull_mono h hu

theorem val_sum_mk {I : Type*} [Fintype I] (x : I → X) (f : I → Ω → ℝ)
    (h : ∀ i, (x i).val = mk (f i)) :
    (∑ i, x i).val = mk (fun t => ∑ i, f i t) := by
  rw [val_sum]
  simp_rw [h]
  rw [show (fun t => ∑ i, f i t) = ∑ i, f i by ext; simp]
  exact (map_sum (Germ.coeAddHom res) f Finset.univ).symm

theorem norm_le_mk {x : X} {f : Ω → ℝ} (hx : x.val = mk f) {b : ℝ} :
    ‖x‖ ≤ b ↔ ∀ᶠ t in res, |f t| ≤ b := by
  rw [norm_le_germ,hx,mk_abs]
  exact mk_le

end X

def tail (n : ℕ) (h : D ≃ₜ D) : Action :=
  Homeomorph.piCongrRight (fun i : ℕ => if n < i then h else Homeomorph.refl D)

theorem tail_apply (n : ℕ) (h : D ≃ₜ D) (t : Ω) (i : ℕ) :
    tail n h t i = (if n < i then h else Homeomorph.refl D) (t i) := rfl

theorem tail_tendsto (h : D ≃ₜ D) (t : Ω) : Tendsto (fun n => tail n h t) atTop (𝓝 t) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [tail_apply, if_neg (not_lt.mpr hn)]
  rfl

/-- Each countable sequence of pullbacks tending pointwise to the identity
converges on a residual set for every real Borel function. -/
theorem residual_tendsto (g : ℕ → Action) (hg : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 t))
    (x : X) : ∀ᶠ t in res, Tendsto (fun n => x.rep (g n t)) atTop (𝓝 (x.rep t)) := by
  have H (U : countableBasis ℝ) : ∀ᶠ t in res, x.rep t ∈ U.val →
      ∀ᶠ n in atTop, x.rep (g n t) ∈ U.val := by
    obtain ⟨V,hV,he⟩ := (x.meas_rep
      ((isBasis_countableBasis ℝ).isOpen U.property).measurableSet).residualEq_isOpen
    have h : ∀ᶠ t in res, ∀ n : ℕ, x.rep (g n t) ∈ U.val ↔ g n t ∈ V :=
      eventually_countable_forall.mpr fun n => (action_res (g n)).eventually he.mem_iff
    filter_upwards [he.mem_iff,h] with t ht ht' hu
    filter_upwards [(hg t).eventually (hV.mem_nhds (ht.mp hu))] with n hn
    exact (ht' n).mpr hn
  filter_upwards [eventually_countable_forall.mpr H] with t ht
  apply (isBasis_countableBasis ℝ).nhds_hasBasis.tendsto_right_iff.mpr
  exact fun U hU => ht ⟨U,hU.1⟩ hU.2

theorem remove_tail {I : Type} [Fintype I] (x : I → X) (h : I → D ≃ₜ D) {b : ℝ}
    (hb : ∀ n, ‖∑ i, X.pull (tail n (h i)) (x i)‖ ≤ b) :
    ‖∑ i, x i‖ ≤ b := by
  have hd (i : I) := residual_tendsto (fun n => tail n (h i)) (tail_tendsto (h i)) (x i)
  have he (n : ℕ) : ∀ᶠ t in res, |∑ i, (x i).rep (tail n (h i) t)| ≤ b :=
    (X.norm_le_mk (X.val_sum_mk _ _ (fun i => X.pull_rep (tail n (h i)) (x i)))).mp (hb n)
  apply (X.norm_le_mk (X.val_sum_mk x (fun i => (x i).rep) (fun i => (x i).mk_rep.symm))).mpr
  filter_upwards [eventually_countable_forall.mpr he,eventually_all.mpr hd] with t ht hs
  exact le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => hs i)).abs
    (Eventually.of_forall ht)

end BL.FX
