import Lean_Code.RK.Defs

/-! # The row norm on a countable forest

In this variant a row test reads just the immediate children.
All masks act in the ambient space.
-/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK

variable {C : Type}

/-- The new edge is stored at the front of the word. -/
def child (t : Vertex C) (n : ℕ) (i : K n) : Vertex C := (t.1, ⟨n,i⟩ :: t.2)

@[simp] theorem child_fst (t : Vertex C) (n : ℕ) (i : K n) : (child t n i).1 = t.1 := rfl

theorem child_inj {t s : Vertex C} {n m : ℕ} {i : K n} {j : K m}
    (h : child t n i = child s m j) : t = s ∧ n = m ∧ HEq i j := by
  simp only [child, Prod.mk.injEq, List.cons.injEq, Sigma.mk.injEq] at h
  exact ⟨Prod.ext h.1 h.2.2, h.2.1⟩

@[simp] theorem child_inj_same {t : Vertex C} {n : ℕ} {i j : K n} :
    child t n i = child t n j ↔ i = j :=
  ⟨fun h => eq_of_heq (child_inj h).2.2, fun h => h ▸ rfl⟩

theorem child_ne (t : Vertex C) (n : ℕ) (i : K n) : child t n i ≠ t := by
  intro h
  have he := congrArg (fun p : Vertex C => p.2.length) h
  simp [child] at he

theorem vertex_cases (t : Vertex C) :
    (∃ c : C, t = (c,[])) ∨ ∃ s n i, t = child s n i := by
  rcases t with ⟨c, _ | ⟨⟨n,i⟩,xs⟩⟩
  · exact .inl ⟨c,rfl⟩
  · exact .inr ⟨(c,xs),n,i,rfl⟩

theorem P_pos (n : ℕ) : 0 < P n := by unfold P; positivity
theorem realP_pos (n : ℕ) : 0 < (P n : ℝ) := Nat.cast_pos.mpr (P_pos n)

def rowSum (x : Vertex C → ℝ) (t : Vertex C) (n : ℕ) : ℝ :=
  ∑ i : K n, |x (child t n i)|

theorem rowSum_mono {x y : Vertex C → ℝ} (h : ∀ t, |x t| ≤ |y t|) (t : Vertex C) (n : ℕ) :
    rowSum x t n ≤ rowSum y t n :=
  Finset.sum_le_sum (fun _ _ => h _)

theorem rowSum_add (x y : Vertex C → ℝ) (t : Vertex C) (n : ℕ) :
    rowSum (x + y) t n ≤ rowSum x t n + rowSum y t n := by
  unfold rowSum
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

structure Bound (x : Vertex C → ℝ) (M : ℝ) : Prop where
  nn : 0 ≤ M
  coord : ∀ t, |x t| ≤ M
  row : ∀ t n, rowSum x t n ≤ M

namespace Bound

variable {x y : Vertex C → ℝ} {a b : ℝ}

theorem mono (h : Bound x a) (hxy : ∀ t, |y t| ≤ |x t|) : Bound y a :=
  ⟨h.nn, fun t => (hxy t).trans (h.coord _),
    fun t n => (rowSum_mono hxy t n).trans (h.row t n)⟩

theorem trans (h : Bound x a) (hab : a ≤ b) : Bound x b :=
  ⟨h.nn.trans hab, fun t => (h.coord t).trans hab, fun t n => (h.row t n).trans hab⟩

theorem add (h : Bound x a) (k : Bound y b) : Bound (x+y) (a+b) :=
  ⟨add_nonneg h.nn k.nn,
    fun t => (abs_add_le ..).trans (add_le_add (h.coord t) (k.coord t)),
    fun t n => (rowSum_add ..).trans (add_le_add (h.row t n) (k.row t n))⟩

theorem smul (h : Bound x a) (r : ℝ) : Bound (r • x) (|r| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn, ?_, ?_⟩
  · intro t
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.coord _) (abs_nonneg _)
  · intro t n
    simpa [rowSum, abs_mul, Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (h.row t n) (abs_nonneg r)

theorem zero : Bound (0 : Vertex C → ℝ) 0 :=
  ⟨le_rfl, by simp, by simp [rowSum]⟩

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Vertex C → ℝ}
    (ht : ∀ p, Tendsto (fun j => f j p) l (𝓝 (x p))) (h : ∀ᶠ j in l, Bound (f j) a) :
    Bound x a := by
  refine ⟨h.exists.choose_spec.nn, fun t => le_of_tendsto (ht t).abs ?_, ?_⟩
  · exact h.mono fun _ hj => hj.coord t
  · intro t n
    apply le_of_tendsto (tendsto_finsetSum (f := fun i j => |f j (child t n i)|)
      univ (fun i _ => (ht _).abs))
    exact h.mono fun _ hj => hj.row t n

end Bound

def boundedSub (C : Type) : Submodule ℝ (Vertex C → ℝ) where
  carrier := {x | ∃ M, Bound x M}
  zero_mem' := ⟨0, Bound.zero⟩
  add_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩; exact ⟨_,h.add k⟩
  smul_mem' := by rintro c x ⟨a,h⟩; exact ⟨_,h.smul c⟩

/-- Bounded row sums, with the maximum of the scalar and row suprema. -/
def Y (C : Type) := ↥(boundedSub C)

namespace Y

instance : AddCommGroup (Y C) := inferInstanceAs (AddCommGroup ↥(boundedSub C))
instance : Module ℝ (Y C) := inferInstanceAs (Module ℝ ↥(boundedSub C))

def val (x : Y C) : Vertex C → ℝ := (show ↥(boundedSub C) from x).val

instance : CoeFun (Y C) (fun _ => Vertex C → ℝ) := ⟨val⟩

def mk (x : Vertex C → ℝ) {a : ℝ} (h : Bound x a) : Y C :=
  (show ↥(boundedSub C) from ⟨x, a,h⟩)

theorem exists_bound (x : Y C) : ∃ a, Bound x.val a := (show ↥(boundedSub C) from x).property

@[simp] theorem mk_apply (x : Vertex C → ℝ) {a : ℝ} (h : Bound x a) (t : Vertex C) :
    mk x h t = x t := rfl

@[ext] theorem ext {x y : Y C} (h : ∀ p, x p = y p) : x = y :=
  Subtype.ext (funext h)

@[simp] theorem zero_apply (t : Vertex C) : (0 : Y C) t = 0 := rfl
@[simp] theorem add_apply (x y : Y C) (t : Vertex C) : (x+y) t = x t + y t := rfl
@[simp] theorem sub_apply (x y : Y C) (t : Vertex C) : (x-y) t = x t - y t := rfl
@[simp] theorem neg_apply (x : Y C) (t : Vertex C) : (-x) t = -x t := rfl
@[simp] theorem smul_apply (a : ℝ) (x : Y C) (t : Vertex C) : (a • x) t = a * x t := rfl

def testValues (x : Y C) : Set ℝ :=
  {v | v = 0 ∨ (∃ t, v = |x t|) ∨ ∃ t n, v = rowSum x t n}

theorem bound_iff {x : Y C} {a : ℝ} : Bound x.val a ↔ a ∈ upperBounds x.testValues := by
  constructor
  · rintro h _ (rfl | ⟨t,rfl⟩ | ⟨t,n,rfl⟩)
    · exact h.nn
    · exact h.coord t
    · exact h.row t n
  · intro h
    exact ⟨h (.inl rfl), fun t => h (.inr (.inl ⟨t,rfl⟩)), fun t n =>
      h (.inr (.inr ⟨t,n,rfl⟩))⟩

theorem lub (x : Y C) : IsLUB x.testValues (sSup x.testValues) := by
  obtain ⟨a,h⟩ := x.exists_bound
  exact isLUB_csSup ⟨0,.inl rfl⟩ ⟨a,bound_iff.mp h⟩

theorem bounded_sup (x : Y C) : Bound x.val (sSup x.testValues) :=
  bound_iff.mpr x.lub.1

theorem sup_le {x : Y C} {a : ℝ} (h : Bound x.val a) : sSup x.testValues ≤ a :=
  x.lub.2 (bound_iff.mp h)

def rowNorm : AddGroupNorm (Y C) where
  toFun x := sSup x.testValues
  map_zero' := le_antisymm (sup_le (x := 0) Bound.zero) (bounded_sup 0).nn
  add_le' x y := sup_le (x := x+y) (x.bounded_sup.add y.bounded_sup)
  neg' x := le_antisymm (sup_le (x := -x) (x.bounded_sup.mono fun t => (abs_neg _).le))
    (sup_le (x := x) ((-x).bounded_sup.mono fun t => (abs_neg _).ge))
  eq_zero_of_map_eq_zero' x h := by
    apply ext
    intro t
    have hh := x.bounded_sup.coord t
    rw [h] at hh
    exact abs_nonpos_iff.mp hh

instance : NormedAddCommGroup (Y C) := rowNorm.toNormedAddCommGroup

instance : NormedSpace ℝ (Y C) where
  norm_smul_le r x := by rw [Real.norm_eq_abs]; exact sup_le (x := r • x) (x.bounded_sup.smul r)

theorem bounded (x : Y C) : Bound x.val ‖x‖ := x.bounded_sup

theorem norm_le {x : Y C} {a : ℝ} (h : Bound x.val a) : ‖x‖ ≤ a := sup_le h

theorem apply_le (x : Y C) (t : Vertex C) : |x t| ≤ ‖x‖ := x.bounded.coord t

theorem row_le (x : Y C) (t : Vertex C) (n : ℕ) : rowSum x t n ≤ ‖x‖ := x.bounded.row t n

theorem mem_abs {x : Vertex C → ℝ} (h : x ∈ boundedSub C) : |x| ∈ boundedSub C := by
  obtain ⟨a,k⟩ := h
  exact ⟨_,k.mono fun p => (abs_abs _).le⟩

instance : Lattice (Y C) := by
  refine Subtype.lattice (P := fun x => x ∈ boundedSub C) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact (boundedSub C).smul_mem _ ((boundedSub C).add_mem ((boundedSub C).add_mem hx hy)
      (mem_abs ((boundedSub C).sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact (boundedSub C).smul_mem _ ((boundedSub C).sub_mem ((boundedSub C).add_mem hx hy)
      (mem_abs ((boundedSub C).sub_mem hy hx)))

instance : IsOrderedAddMonoid (Y C) where
  add_le_add_left _ _ h _ t := add_le_add_left (show _ ≤ _ from h t) _

instance : PosSMulMono ℝ (Y C) where
  smul_le_smul_of_nonneg_left _ ha _ _ h t := mul_le_mul_of_nonneg_left (h t) ha

theorem le_def {x y : Y C} : x ≤ y ↔ ∀ t, x t ≤ y t := Iff.rfl
theorem nonneg {x : Y C} : 0 ≤ x ↔ ∀ t, 0 ≤ x t := Iff.rfl

@[simp] theorem abs_apply (x : Y C) (t : Vertex C) : |x| t = |x t| := rfl
@[simp] theorem sup_apply (x y : Y C) (t : Vertex C) : (x ⊔ y) t = max (x t) (y t) := rfl
@[simp] theorem inf_apply (x y : Y C) (t : Vertex C) : (x ⊓ y) t = min (x t) (y t) := rfl

instance : HasSolidNorm (Y C) where
  solid := by
    intro x y h
    exact norm_le (y.bounded.mono h)

def ev (t : Vertex C) : Y C →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    {toFun x := x t
     map_add' _ _ := rfl
     map_smul' _ _ := rfl} 1 (fun x => by
        change ‖x t‖ ≤ 1 * ‖x‖
        simpa [Real.norm_eq_abs] using x.apply_le t)

@[simp] theorem ev_apply (t : Vertex C) (x : Y C) : ev t x = x t := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Y C) (t : Vertex C) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := map_sum (ev t) _ _

instance : CompleteSpace (Y C) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have ht (t : Vertex C) : ∃ a : ℝ, Tendsto (fun n => x n t) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (((ev t).uniformContinuous.comp_cauchySeq hx))
  choose y hy using ht
  obtain ⟨R,_,hR⟩ := cauchySeq_bdd hx
  have hb : Bound y (R + ‖x 0‖) := by
    apply Bound.limit (f := fun n => (x n).val) hy
    refine Eventually.of_forall fun n => (x n).bounded.trans ?_
    have h := hR n 0
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add (x n) (x 0)).trans (add_le_add_left h.le _)
  refine ⟨mk y hb,Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx (ε/2) (half_pos he)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply norm_le
  apply Bound.limit (l := atTop) (f := fun m => (x n - x m).val)
  · intro t
    exact tendsto_const_nhds.sub (hy t)
  · filter_upwards [eventually_ge_atTop N] with m hm
    have h := hN n hn m hm
    rw [dist_eq_norm] at h
    exact (x n-x m).bounded.trans h.le

end Y
end BL.RK
