import Lean_Code.Preduals.Coordinate.Grids

/-!
# The union of the finite stages and its Riesz decomposition

The discrete topology here merely supplies the ambient supremum norm.
Interpolation is first performed pointwise and then averaged in the
finitely many coordinates of a common stage.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction
noncomputable section

namespace BL.A3.Grid

scoped instance (priority := high) ptTopology : TopologicalSpace Point := ⊥
scoped instance ptDiscrete : DiscreteTopology Point := ⟨rfl⟩

abbrev Ambient := Point →ᵇ ℝ

def stages : Submodule ℝ Ambient where
  carrier := {f | ∃ J m, Stage J m f}
  zero_mem' := ⟨∅, 0, stage_const _ _ 0⟩
  add_mem' := by
    rintro f g ⟨J,m,hf⟩ ⟨L,n,hg⟩
    exact ⟨J ∪ L, max m n, (hf.mono Finset.subset_union_left (le_max_left _ _)).add
      (hg.mono Finset.subset_union_right (le_max_right _ _))⟩
  smul_mem' := by
    rintro a f ⟨J,m,hf⟩
    exact ⟨J,m,hf.smul a⟩

def Table := ↥stages

instance : NormedAddCommGroup Table := inferInstanceAs (NormedAddCommGroup ↥stages)
instance : NormedSpace ℝ Table := inferInstanceAs (NormedSpace ℝ ↥stages)
instance : PartialOrder Table := inferInstanceAs (PartialOrder ↥stages)
instance : IsOrderedAddMonoid Table := inferInstanceAs (IsOrderedAddMonoid ↥stages)

def val (f : Table) : Point → ℝ := f.val

theorem le_iff {x y : Table} : x ≤ y ↔ ∀ s, val x s ≤ val y s := Iff.rfl

scoped instance tablePositive : PosSMulMono ℝ Table where
  smul_le_smul_of_nonneg_left := by
    intro c hc x y h
    exact le_iff.mpr fun s => mul_le_mul_of_nonneg_left (le_iff.mp h s) hc

def one : Table := ⟨1, ∅, 0, stage_const _ _ 1⟩

@[simp] theorem val_one (s : Point) : val one s = 1 := rfl
@[simp] theorem val_zero (s : Point) : val 0 s = 0 := rfl
@[simp] theorem val_add (x y : Table) (s : Point) : val (x+y) s = val x s + val y s := rfl
@[simp] theorem val_sub (x y : Table) (s : Point) : val (x-y) s = val x s - val y s := rfl
@[simp] theorem val_neg (x : Table) (s : Point) : val (-x) s = -val x s := rfl
@[simp] theorem val_smul (c : ℝ) (x : Table) (s : Point) : val (c • x) s = c * val x s := rfl
@[simp] theorem val_sum {α : Type*} (s : Finset α) (g : α → Table) (p : Point) :
    val (∑ i ∈ s, g i) p = ∑ i ∈ s, val (g i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add, ih]

theorem val_inj {x y : Table} (h : ∀ s, val x s = val y s) : x = y :=
  le_antisymm (le_iff.mpr fun s => (h s).le) (le_iff.mpr fun s => (h s).ge)

theorem one_nonneg : 0 ≤ one := le_iff.mpr fun _ => zero_le_one

theorem val_abs_le (x : Table) (s : Point) : |val x s| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact x.val.norm_coe_le_norm s

theorem norm_iff (x : Table) (r : ℝ) : ‖x‖ ≤ r ↔ -r • one ≤ x ∧ x ≤ r • one := by
  change ‖x.val‖ ≤ r ↔ _
  rw [BoundedContinuousFunction.norm_le_of_nonempty, le_iff, le_iff, ← forall_and]
  exact forall_congr' fun s => by
    change ‖val x s‖ ≤ r ↔ _
    simp only [Real.norm_eq_abs, abs_le, val_smul, val_one, mul_one]

theorem neg_norm_le (x : Table) : (-‖x‖) • one ≤ x := ((norm_iff x _).mp le_rfl).1
theorem le_norm (x : Table) : x ≤ ‖x‖ • one := ((norm_iff x _).mp le_rfl).2

theorem one_norm : ‖one‖ = 1 := by
  apply le_antisymm
  · rw [norm_iff]
    exact ⟨le_iff.mpr (fun s => by simp), by simp⟩
  · simpa using val_abs_le one (fun _ => Sum.inl 0)

def pack {J : Finset Index} {m : ℕ} (f : Point → ℝ) (h : Stage J m f)
    (r : ℝ) (hb : ∀ s, |f s| ≤ r) : Table :=
  ⟨BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (r+r)
    (fun s t => by rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hb s) (hb t))),
    J, m, h⟩

theorem common (x y z : Table) :
    ∃ J m, Stage J m (val x) ∧ Stage J m (val y) ∧ Stage J m (val z) := by
  obtain ⟨J,m,hx⟩ := x.property
  obtain ⟨K,n,hy⟩ := y.property
  obtain ⟨L,k,hz⟩ := z.property
  refine ⟨(J ∪ K) ∪ L, max (max m n) k, hx.mono ?_ (by omega), hy.mono ?_ (by omega),
    hz.mono ?_ (by omega)⟩
  · exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  · exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  · exact Finset.subset_union_right

private theorem fixed_interpolation {J : Finset Index} {m : ℕ}
    {x y z : Point → ℝ} (hx : Stage J m x) (hy : Stage J m y) (hz : Stage J m z)
    (h₁ : 0 ≤ x) (h₂ : 0 ≤ y) (h₃ : 0 ≤ z) (h₄ : z ≤ x+y) :
    ∃ w, Stage J m w ∧ 0 ≤ w ∧ w ≤ x ∧ w ≤ z ∧ z-w ≤ y := by
  have aux (L : Finset Index) (hl : L ⊆ J) :
      ∃ w, Depends J w ∧ Reads m w ∧ (∀ i ∈ L, fixAt m i w = w) ∧
        0 ≤ w ∧ w ≤ x ∧ w ≤ z ∧ z-w ≤ y := by
    induction L using Finset.induction_on with
    | empty =>
      refine ⟨z ⊓ x, ?_, ?_, by simp, le_inf h₃ h₁, inf_le_right, inf_le_left, ?_⟩
      · intro s t h
        exact congrArg₂ (· ⊓ ·) (hz.dep s t h) (hx.dep s t h)
      · intro s i b c h
        exact congrArg₂ (· ⊓ ·) (hz.read s i b c h) (hx.read s i b c h)
      · rw [sub_le_comm]
        exact le_inf (sub_le_self _ h₂) (sub_le_iff_le_add.mpr h₄)
    | @insert i L hi ih =>
      have hij := hl (Finset.mem_insert_self i L)
      obtain ⟨w, hw, hr, hfix, hw₀, hwx, hwz, hwy⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert _ _) hl)
      have hm := fixAt_mono m i
      have hf₀ : fixAt m i 0 = 0 := (fixed_iff i).mpr ((stage_const J m 0).stable i)
      have hfx := (fixed_iff i).mpr (hx.stable i)
      have hfy := (fixed_iff i).mpr (hy.stable i)
      have hfz := (fixed_iff i).mpr (hz.stable i)
      refine ⟨fixAt m i w, fixAt_dep hw hij, fixAt_reads hr i, ?_,
        hf₀.ge.trans (hm hw₀), (hm hwx).trans_eq hfx, (hm hwz).trans_eq hfz, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact (fixed_iff _).mpr (stable_fixAt _ _ _)
        · rw [fixAt_comm m (show j ≠ i by rintro rfl; exact hi h), hfix j h]
      · have hb := hm hwy
        rwa [fixAt_sub, hfz, hfy] at hb
  obtain ⟨w, hw, hr, hf, he⟩ := aux J (Finset.Subset.refl _)
  refine ⟨w, ⟨hw, hr, fun i => ?_⟩, he⟩
  by_cases hi : i ∈ J
  · exact (fixed_iff _).mp (hf i hi)
  · exact stable_outside hw hi

/-- Riesz decomposition on the dense table space, before taking its completion. -/
theorem split {x y z : Table} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ≤ x+y) : ∃ w, 0 ≤ w ∧ w ≤ x ∧ w ≤ z ∧ z-w ≤ y := by
  obtain ⟨J,m,hfx,hfy,hfz⟩ := common x y z
  obtain ⟨w, hw, h₁, h₂, h₃, h₄⟩ := fixed_interpolation hfx hfy hfz
    (le_iff.mp hx) (le_iff.mp hy) (le_iff.mp hz) (le_iff.mp h)
  have hb (s : Point) : |w s| ≤ ‖x‖ := by
    rw [abs_of_nonneg (h₁ s)]
    exact (h₂ s).trans ((le_abs_self _).trans (val_abs_le x s))
  exact ⟨pack w hw _ hb, le_iff.mpr h₁, le_iff.mpr h₂, le_iff.mpr h₃, le_iff.mpr h₄⟩

end BL.A3.Grid
