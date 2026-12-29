import Lean_Code.RK.Lift

/-! # The finite-coordinate ideal and the separable part -/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK.Y

variable {C : Type}

def fd (C : Type) : Submodule ℝ (Y C) where
  carrier := {x | ∃ S : Set (Vertex C), S.Finite ∧ ∀ t ∉ S, x t = 0}
  zero_mem' := ⟨∅,finite_empty,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨S,hS,e⟩ ⟨T,hT,f⟩
    exact ⟨S ∪ T,hS.union hT,fun p hp => by
      simp [e p (fun h => hp (.inl h)),f p (fun h => hp (.inr h))]⟩
  smul_mem' := by
    rintro r a ⟨S,hS,e⟩
    exact ⟨S,hS,fun p hp => by simp [e p hp]⟩

def raw (C : Type) : Submodule ℝ (Y C) := (fd C).topologicalClosure

theorem raw_closed : IsClosed (raw C : Set (Y C)) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_raw_finite {x : Y C} {S : Set (Vertex C)} (h : S.Finite)
    (hx : ∀ t ∉ S, x t = 0) : x ∈ raw C :=
  (fd C).le_topologicalClosure ⟨S,h,hx⟩

theorem atom_raw (p : Vertex C) : atom p ∈ raw C := by
  classical
  exact mem_raw_finite (finite_singleton p) fun t ht => by rw [atom_apply, if_neg (show t ≠ p from ht)]

theorem mask_raw (x : Y C) {S : Set (Vertex C)} (h : S.Finite) : mask S x ∈ raw C :=
  mem_raw_finite h (fun _ hp => mask_of_notMem hp _)

theorem cut_le {x y : Y C} {S : Set (Vertex C)} (h : ∀ t ∉ S, |x t| ≤ |y t|) :
    ‖mask Sᶜ x‖ ≤ ‖y‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [le_def]
  intro p
  by_cases hp : p ∈ Sᶜ
  · rw [abs_apply,abs_apply,mask_of_mem hp]
    exact h p hp
  · rw [abs_apply,abs_apply,mask_of_notMem hp,abs_zero]
    exact abs_nonneg _

theorem cut_mono {x y : Y C} {S T : Set (Vertex C)}
    (hst : S ⊆ T) (h : ∀ t ∉ T, |x t| ≤ |y t|) :
    ‖mask Tᶜ x‖ ≤ ‖mask Sᶜ y‖ :=
  cut_le fun t ht => by rw [mask_of_mem (show t ∈ Sᶜ from fun h' => ht (hst h'))]; exact h t ht

theorem mem_raw_iff (x : Y C) :
    x ∈ raw C ↔ ∀ ε > 0, ∃ S : Set (Vertex C), S.Finite ∧ ‖mask Sᶜ x‖ < ε := by
  constructor
  · intro hx ε he
    obtain ⟨y,⟨S,hS,e⟩,hxy⟩ := Metric.mem_closure_iff.mp
      (show x ∈ closure (fd C : Set (Y C)) from hx) ε he
    rw [dist_eq_norm] at hxy
    exact ⟨S,hS,lt_of_le_of_lt (cut_le fun t ht => by simp [e t ht]) hxy⟩
  · intro h
    rw [← SetLike.mem_coe,← raw_closed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨S,hS,e⟩ := h ε he
    refine ⟨mask S x,mask_raw _ hS,?_⟩
    rw [dist_eq_norm,sub_eq_iff_eq_add'.mpr (mask_add_compl S x).symm]
    exact e

theorem raw_solid {x y : Y C} (hy : y ∈ raw C) (h : |x| ≤ |y|) : x ∈ raw C := by
  apply (mem_raw_iff _).mpr
  intro ε he
  obtain ⟨S,hS,e⟩ := (mem_raw_iff _).mp hy ε he
  exact ⟨S,hS,lt_of_le_of_lt (cut_mono (subset_refl _) (fun t _ => h t)) e⟩

theorem raw_abs {x : Y C} (hx : x ∈ raw C) : |x| ∈ raw C :=
  raw_solid hx (abs_abs _).le

theorem raw_dom {x y : Y C} (hy : y ∈ raw C) (h : |x| ≤ y) : x ∈ raw C :=
  raw_solid hy (h.trans (le_abs_self _))

theorem raw_between {x y : Y C} (hy : y ∈ raw C) (hx : 0 ≤ x) (h : x ≤ y) : x ∈ raw C :=
  raw_dom hy ((abs_of_nonneg hx).le.trans h)

def U (C : Type) : Submodule ℝ (Y C) := (raw C).comap delta.toLinearMap

theorem mem_U {x : Y C} : x ∈ U C ↔ delta x ∈ raw C := Iff.rfl

theorem U_closed : IsClosed (U C : Set (Y C)) := raw_closed.preimage delta.continuous

theorem lift_mem_U {x : Y C} (h : x ∈ raw C) : lift x ∈ U C := by
  rwa [mem_U,delta_lift]

def root (t : Vertex C) : Y C := lift (atom t)

theorem root_pos (t : Vertex C) : 0 ≤ root t := lift_pos (atom_nonneg _)
theorem root_U (t : Vertex C) : root t ∈ U C := lift_mem_U (atom_raw t)

theorem root_here (t : Vertex C) : 1 ≤ root t t := by
  classical
  simpa [root] using le_def.mp (le_lift (atom_nonneg t)) t

theorem raw_induction {Z : Type*} [TopologicalSpace Z] [T2Space Z] {f g : Y C → Z}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ fd C, f x = g x)
    {x : Y C} (hx : x ∈ raw C) : f x = g x :=
  closure_minimal (s := (fd C : Set (Y C))) (t := {x | f x = g x})
    (fun z hz => h z hz) (isClosed_eq hf hg) hx

theorem mem_fd_sum {x : Y C} (hx : x ∈ fd C) :
    ∃ s : Finset (Vertex C), x = ∑ p ∈ s, x p • atom p := by
  classical
  obtain ⟨S,hS,e⟩ := hx
  refine ⟨hS.toFinset,?_⟩
  rw [← mask_finset,hS.coe_toFinset]
  ext p
  by_cases hp : p ∈ S
  · exact (mask_of_mem hp _).symm
  · rw [mask_of_notMem hp,e p hp]

theorem U_le_clspan :
    U C ≤ (Submodule.span ℝ (Set.range root)).topologicalClosure := by
  intro x hx
  let V := Submodule.span ℝ (Set.range (root (C := C)))
  have h : ∀ z ∈ fd C, lift z ∈ V := by
    intro z hz
    obtain ⟨s,e⟩ := mem_fd_sum hz
    rw [e,map_sum]
    refine V.sum_mem fun p _ => ?_
    rw [map_smul]
    exact V.smul_mem _ (Submodule.subset_span (mem_range_self p))
  have h' : lift (delta x) ∈ V.topologicalClosure :=
    closure_minimal (s := (fd C : Set (Y C)))
      (t := lift ⁻¹' (V.topologicalClosure : Set (Y C)))
      (fun z hz => V.le_topologicalClosure (h z hz))
      (V.isClosed_topologicalClosure.preimage lift.continuous) (mem_U.mp hx)
  rwa [lift_delta] at h'

theorem U_separable [Countable C] : TopologicalSpace.IsSeparable (U C : Set (Y C)) :=
  (TopologicalSpace.isSeparable_closure.mpr
    ((Set.countable_range (root (C := C))).isSeparable.span (R := ℝ))).mono U_le_clspan

def parRow (p : Vertex C) : Vertex C × ℕ := match p with
  | (c,[]) => ((c,[]),0)
  | (c,⟨n,_⟩ :: xs) => ((c,xs),n)

@[simp] theorem parRow_child (t : Vertex C) (n : ℕ) (i : K n) :
    parRow (child t n i) = (t,n) := rfl

theorem raw_rows {x : Y C} (hx : x ∈ raw C) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Set (Vertex C × ℕ), S.Finite ∧ ∀ t n, (t,n) ∉ S → rowSum x t n < ε := by
  obtain ⟨S,hS,e⟩ := (mem_raw_iff _).mp hx ε he
  refine ⟨parRow '' S,hS.image _,fun t n hn => ?_⟩
  have hh (i : K n) : child t n i ∈ Sᶜ := fun h => hn ⟨_,h,rfl⟩
  have eq : rowSum x t n = rowSum (mask Sᶜ x) t n := by
    simp only [rowSum,mask_of_mem (hh _)]
  rw [eq]
  exact lt_of_le_of_lt (row_le ..) e

theorem raw_row_null {x : Y C} (hx : x ∈ raw C) (t : Vertex C) :
    Tendsto (rowSum x t) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨S,hS,e⟩ := raw_rows hx he
  obtain ⟨N,hN⟩ := (hS.image Prod.snd).bddAbove
  refine ⟨N+1,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rowSum_nn ..)]
  exact e t n fun h => (not_lt.mpr (hN (mem_image_of_mem Prod.snd h))) hn

end BL.RK.Y
