import Lean_Code.Approximation.Weighted.Defs

/-! # Closedness, order, and separability of the weighted diagonal -/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
noncomputable section

namespace BL.A1.Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}

instance l2PosSMulMono : PosSMulMono ℝ (H μ) where
  smul_le_smul_of_nonneg_left := by
    intro c hc f g h
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c g, (Lp.coeFn_le f g).mpr h]
      with x hf hg hfg
    rw [hf, hg]
    exact mul_le_mul_of_nonneg_left hfg hc

theorem cut_mono {s : Set Ω} (hs : MeasurableSet s) : Monotone (cut μ hs) := by
  intro f g h
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [cut_ae hs f, cut_ae hs g, (Lp.coeFn_le f g).mpr h] with x hf hg hfg
  rw [hf, hg]
  exact Set.indicator_le_indicator hfg

@[simp] theorem cut_abs {s : Set Ω} (hs : MeasurableSet s) (f : H μ) :
    cut μ hs |f| = |cut μ hs f| := by
  apply Lp.ext
  filter_upwards [cut_ae hs |f|, Lp.coeFn_abs (cut μ hs f), cut_ae hs f, Lp.coeFn_abs f]
    with x h₁ h₂ h₃ h₄
  by_cases h : x ∈ s <;> simp [h₁, h₂, h₃, h₄, h]

theorem abs_smul_l2 {r : ℝ} (hr : 0 < r) (f : H μ) : |r • f| = r • |f| := by
  have he := (OrderIso.smulRight hr).map_sup f (-f)
  rw [OrderIso.smulRight_apply, OrderIso.smulRight_apply, OrderIso.smulRight_apply,
    smul_neg] at he
  exact he.symm

variable (D : Weighted μ I)

theorem graph_closed : IsClosed (D.graph : Set D.Ambient) := by
  change IsClosed {x : D.Ambient | ∀ i : I,
    x (some i) = D.w i • cut μ (D.meas i) (x none)}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  let e := lp.evalCLM ℝ (fun _ : Option I => H μ) D.exponent
  let A := D.w i • (cut μ (D.meas i)).comp (e none)
  exact isClosed_eq (e (some i)).continuous A.continuous

instance complete : CompleteSpace D.X :=
  IsClosed.completeSpace_coe (hs := D.graph_closed)

private def ambSup (x y : D.Ambient) : D.Ambient :=
  ⟨fun i => x i ⊔ y i, ((lp.memℓp x).norm.add (lp.memℓp y).norm).mono fun i =>
    norm_sup_le_add (x i) (y i)⟩

private def ambInf (x y : D.Ambient) : D.Ambient :=
  ⟨fun i => x i ⊓ y i, ((lp.memℓp x).norm.add (lp.memℓp y).norm).mono fun i =>
    norm_inf_le_add (x i) (y i)⟩

instance ambientLattice : Lattice D.Ambient where
  le x y := ∀ i, x i ≤ y i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g i := (h i).trans (g i)
  le_antisymm _ _ h g := lp.ext (funext fun i => le_antisymm (h i) (g i))
  sup := D.ambSup
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h g i := sup_le (h i) (g i)
  inf := D.ambInf
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h g i := le_inf (h i) (g i)

instance ambientOrdered : IsOrderedAddMonoid D.Ambient where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c i)
  add_le_add_right _ _ h c i := add_le_add_right (h i) (c i)

instance ambientPositive : PosSMulMono ℝ D.Ambient where
  smul_le_smul_of_nonneg_left _ hr _ _ h i := smul_le_smul_of_nonneg_left (h i) hr

instance ambientSolid : HasSolidNorm D.Ambient where
  solid := by
    intro x y h
    exact lp.norm_mono D.exponent_ne_zero fun i =>
      norm_le_norm_of_abs_le_abs (show |x i| ≤ |y i| from h i)

theorem abs_mem_graph {x : D.Ambient} (hx : x ∈ D.graph) : |x| ∈ D.graph := by
  intro i
  change |x (some i)| = D.w i • cut μ (D.meas i) |x none|
  rw [hx i, abs_smul_l2 (D.pos i), cut_abs]

instance lattice : Lattice D.X := by
  refine Subtype.lattice (P := fun x => x ∈ D.graph) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact D.graph.smul_mem _ (D.graph.add_mem (D.graph.add_mem hx hy)
      (D.abs_mem_graph (D.graph.sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact D.graph.smul_mem _ (D.graph.sub_mem (D.graph.add_mem hx hy)
      (D.abs_mem_graph (D.graph.sub_mem hy hx)))

instance ordered : IsOrderedAddMonoid D.X where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c.val i)
  add_le_add_right _ _ h c i := add_le_add_right (h i) (c.val i)

instance positive : PosSMulMono ℝ D.X where
  smul_le_smul_of_nonneg_left _ hr _ _ h i := smul_le_smul_of_nonneg_left (h i) hr

instance solid : HasSolidNorm D.X where
  solid := by
    intro x y h
    change ‖x.val‖ ≤ ‖y.val‖
    exact norm_le_norm_of_abs_le_abs (show |x.val| ≤ |y.val| from h)

@[simp] theorem ι_abs (x : D.X) : D.ι |x| = |D.ι x| := rfl

theorem ι_le_iff (x y : D.X) : D.ι x ≤ D.ι y ↔ x ≤ y := by
  refine ⟨?_, fun h => h none⟩
  intro h i
  cases i with
  | none => exact h
  | some i =>
    rw [D.coord, D.coord]
    exact smul_le_smul_of_nonneg_left (cut_mono _ h) (D.pos i).le

theorem ι_mono : Monotone D.ι := fun x y h => (D.ι_le_iff x y).mpr h

@[simp] theorem ι_nonneg_iff (x : D.X) : 0 ≤ D.ι x ↔ 0 ≤ x := by
  simpa only [map_zero] using D.ι_le_iff 0 x

/-- Countably many single-coordinate images have separable closed span,
and the coordinate sums converge to every vector in the ambient space. -/
theorem ambient_separable [Countable I] [SeparableSpace (H μ)] :
    SeparableSpace D.Ambient := by
  classical
  let e := lp.singleContinuousLinearMap ℝ (fun _ : Option I => H μ) D.exponent
  let S : Set D.Ambient := ⋃ i, Set.range (e i)
  have hc : TopologicalSpace.IsSeparable S := by
    apply TopologicalSpace.IsSeparable.iUnion
    intro i
    simpa only [Set.image_univ] using
      (isSeparable_univ_iff.mpr (inferInstance : SeparableSpace (H μ))).image (e i).continuous
  apply isSeparable_univ_iff.mp
  apply (hc.span (R := ℝ)).closure.mono
  intro x _
  have hsum : HasSum (fun i => e i (x i)) x :=
    lp.hasSum_single (show D.exponent ≠ ∞ from ENNReal.ofReal_ne_top) x
  exact mem_closure_of_tendsto hsum (Eventually.of_forall fun s =>
    (Submodule.span ℝ S).sum_mem fun i _ =>
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, x i, rfl⟩))

instance separable [Countable I] [SeparableSpace (H μ)] : SeparableSpace D.X := by
  let : SeparableSpace D.Ambient := D.ambient_separable
  exact ((isSeparable_univ_iff.mpr this).mono
    (Set.subset_univ (D.graph : Set D.Ambient))).separableSpace

end BL.A1.Weighted
