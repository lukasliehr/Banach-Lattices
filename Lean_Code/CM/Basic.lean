import Lean_Code.Core.Order

/-! # The real K-functional of a nested couple -/

open Filter Topology Set
noncomputable section
namespace BL.CM

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y)

def K (t : ℝ) (x : Y) : ℝ :=
  sInf (Set.range fun u : X => ‖u‖ + t * ‖x - ι u‖)

def Sends (x y : Y) (U : X →L[ℝ] X) (V : Y →L[ℝ] Y) : Prop :=
  (∀ u, V (ι u) = ι (U u)) ∧ V x = y

theorem k_le {t : ℝ} (ht : 0 < t) (x : Y) (u : X) :
    K ι t x ≤ ‖u‖ + t * ‖x - ι u‖ := by
  refine csInf_le ⟨0,?_⟩ (mem_range_self u)
  rintro _ ⟨v,rfl⟩
  exact add_nonneg (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))

theorem le_k {t C : ℝ} (_ht : 0 < t) (x : Y)
    (h : ∀ u : X, C ≤ ‖u‖ + t * ‖x - ι u‖) : C ≤ K ι t x := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨u,rfl⟩
  exact h u

theorem k_nonneg {t : ℝ} (ht : 0 < t) (x : Y) : 0 ≤ K ι t x :=
  le_k ι ht x (fun _ => add_nonneg (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _)))

theorem k_le_norm {t : ℝ} (ht : 0 < t) (x : Y) : K ι t x ≤ t * ‖x‖ := by
  simpa using k_le ι ht x 0

theorem k_le_source {t : ℝ} (ht : 0 < t) (x : X) : K ι t (ι x) ≤ ‖x‖ := by
  simpa using k_le ι ht (ι x) x

theorem k_lower (hi : ‖ι‖ ≤ 1) {t : ℝ} (ht : 0 < t) (x : Y) :
    min 1 t * ‖x‖ ≤ K ι t x := by
  apply le_k ι ht
  intro u
  have hh : ‖ι u‖ ≤ ‖u‖ := by simpa using ι.le_of_opNorm_le hi u
  calc
    _ ≤ min 1 t * (‖x - ι u‖ + ‖ι u‖) :=
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x (ι u)) (by positivity)
    _ ≤ t * ‖x - ι u‖ + 1 * ‖u‖ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg _))
        (mul_le_mul (min_le_left ..) hh (norm_nonneg _) zero_le_one)
    _ = _ := by rw [one_mul,add_comm]

theorem closure_of_dom {x y : Y} (hx : x ∈ closure (Set.range ι))
    (h : ∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) : y ∈ closure (Set.range ι) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hx (ε/2) (by positivity)
  rw [dist_eq_norm] at hu
  let t := (2 * ‖u‖ + 1) / ε
  have ht : 0 < t := by unfold t; positivity
  have hte : t * ε = 2 * ‖u‖ + 1 := div_mul_cancel₀ _ hε.ne'
  have hy : K ι t y < t * ε := by
    refine ((h t ht).trans (k_le ι ht x u)).trans_lt ?_
    nlinarith [mul_lt_mul_of_pos_left hu ht]
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (range_nonempty _) hy
  refine ⟨ι v,mem_range_self _,?_⟩
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left ((le_add_of_nonneg_left (norm_nonneg v)).trans_lt hv) ht.le

private theorem unit_form {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x : Y) (hx : x ≠ 0) : ∃ f : StrongDual ℝ Y, f x = 1 := by
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℝ x
  refine ⟨‖x‖⁻¹ • g,?_⟩
  change ‖x‖⁻¹ * g x = 1
  rw [hg]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem sends_of_notMem {x : Y} (hx : x ∉ closure (Set.range ι)) (y : Y) :
    ∃ U V, Sends ι x y U V := by
  let M := ι.range.topologicalClosure
  let : IsClosed (M : Set Y) := ι.range.isClosed_topologicalClosure
  have hne : M.mkQL x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨f,hf⟩ := unit_form _ hne
  refine ⟨0,(f.comp M.mkQL).smulRight y,?_,?_⟩
  · intro u
    have hu : M.mkQL (ι u) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (ι.range.le_topologicalClosure (mem_range_self u))
    simp [hu]
  · change f (M.mkQL x) • y = y
    rw [hf,one_smul]

theorem sends_of_range {x : Y} (hx : x ≠ 0) (u : X) :
    ∃ U V, Sends ι x (ι u) U V := by
  obtain ⟨f,hf⟩ := unit_form x hx
  exact ⟨(f.comp ι).smulRight u,f.smulRight (ι u),fun v => by simp,by simp [hf]⟩

theorem k_add {t : ℝ} (ht : 0 < t) (x y : Y) :
    K ι t (x+y) ≤ K ι t x + K ι t y := by
  rw [← sub_le_iff_le_add]
  apply le_k ι ht
  intro u
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_k ι ht
  intro v
  rw [sub_le_iff_le_add']
  refine (k_le ι ht _ (u+v)).trans ?_
  rw [map_add,add_sub_add_comm]
  linarith [norm_add_le u v,mul_le_mul_of_nonneg_left
    (norm_add_le (x - ι u) (y - ι v)) ht.le]

theorem k_smul_le {t : ℝ} (ht : 0 < t) (x : Y) (c : ℝ) (hc : 0 < c) :
    K ι t (c • x) ≤ c * K ι t x := by
  rw [← div_le_iff₀' hc]
  apply le_k ι ht
  intro u
  rw [div_le_iff₀' hc]
  refine (k_le ι ht _ (c • u)).trans ?_
  rw [map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  exact le_of_eq (by ring)

theorem sends_of_scaled
    (hcal : ∀ x y : Y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) → ∃ U V, Sends ι x y U V)
    {x y : Y} {C : ℝ} (hc : 0 < C) (h : ∀ t : ℝ, 0 < t → K ι t y ≤ C * K ι t x) :
    ∃ U V, Sends ι x y U V := by
  have hy (t : ℝ) (ht : 0 < t) : K ι t (C⁻¹ • y) ≤ K ι t x := by
    apply (k_smul_le ι ht y C⁻¹ (inv_pos.mpr hc)).trans
    exact (inv_mul_le_iff₀ hc).mpr (h t ht)
  obtain ⟨U,V,hUV,hV⟩ := hcal x _ hy
  refine ⟨C • U,C • V,?_,?_⟩
  · intro u; simp [hUV]
  · simp [hV,hc.ne']

end BL.CM
