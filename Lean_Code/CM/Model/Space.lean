import Lean_Code.Core.Order

/-! Closed sublattices of real supremum products used by the Calderón couple. -/

open Filter Topology Set Classical
open scoped ENNReal

noncomputable section
namespace BL.CM

def Bounded {I : Type} (f : I → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C

variable {I J : Type}

structure Spec (I : Type) where
  ok : (I → ℝ) → Prop
  zero : ok 0
  add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i)
  mul : ∀ c : ℝ, ∀ {f}, ok f → ok (fun i => c * f i)
  sup : ∀ {f g}, ok f → ok g → ok (fun i => max (f i) (g i))
  inf : ∀ {f g}, ok f → ok g → ok (fun i => min (f i) (g i))
  closed : ∀ f, Bounded f →
    (∀ δ : ℝ, 0 < δ → ∃ g, ok g ∧ ∀ i, |f i - g i| ≤ δ) → ok f

def Spec.mod (S : Spec I) : Submodule ℝ (lp (fun _ : I => ℝ) ∞) where
  carrier := {x | S.ok x.val}
  zero_mem' := S.zero
  add_mem' := fun hx hy => S.add hx hy
  smul_mem' := fun c _ hx => S.mul c hx

abbrev El (S : Spec I) := ↥S.mod

namespace El
variable {S : Spec I} {T : Spec J}

/-- Scalar coordinates. -/
def val (x : El S) (i : I) : ℝ := (Subtype.val x) i

theorem ok (x : El S) : S.ok (val x) := x.property
theorem le (x : El S) (i : I) : |val x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using!
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (Subtype.val x) i)

theorem bdd (x : El S) : Bounded (val x) :=
  ⟨_, norm_nonneg _, le x⟩

theorem bound (x : El S) {C : ℝ} (h : 0 ≤ C) (hx : ∀ i, |val x i| ≤ C) : ‖x‖ ≤ C :=
  lp.norm_le_of_forall_le (f := Subtype.val x) h (fun i => by
    simpa only [Real.norm_eq_abs] using! hx i)

@[ext] theorem ext {x y : El S} (h : ∀ i, val x i = val y i) : x = y :=
  Subtype.ext (lp.ext (funext h))

def make (S : Spec I) (f : I → ℝ) (h : S.ok f) (b : Bounded f) : El S :=
  ⟨⟨f, memℓp_infty_iff.mpr (by
    obtain ⟨C,_,hb⟩ := b
    exact ⟨C, by rintro _ ⟨i,rfl⟩; simpa only [Real.norm_eq_abs] using! hb i⟩)⟩, h⟩

@[simp] theorem make_val (f : I → ℝ) (h : S.ok f) (b : Bounded f) (i : I) :
    val (make S f h b) i = f i := rfl
@[simp] theorem zero (i : I) : val (0 : El S) i = 0 := rfl
@[simp] theorem add (x y : El S) (i : I) : val (x+y) i = val x i + val y i := rfl
@[simp] theorem sub (x y : El S) (i : I) : val (x-y) i = val x i - val y i := rfl
@[simp] theorem neg (x : El S) (i : I) : val (-x) i = -val x i := rfl
@[simp] theorem smul (x : El S) (i : I) (r : ℝ) : val (r • x) i = r * val x i := rfl

def coord (S : Spec I) (i : I) : El S →L[ℝ] ℝ :=
  (lp.evalCLM ℝ _ ∞ i).comp S.mod.subtypeL

@[simp] theorem coord_apply (i : I) (x : El S) : coord S i x = val x i := rfl
@[simp] theorem sum {A : Type} (s : Finset A) (f : A → El S) (i : I) :
    val (∑ a ∈ s, f a) i = ∑ a ∈ s, val (f a) i := map_sum (coord S i) f s

private theorem bounded_maxmin (x y : El S) (f : ℝ → ℝ → ℝ)
    (h : ∀ r t, f r t = r ∨ f r t = t) :
    Bounded (fun i => f (val x i) (val y i)) := by
  refine ⟨max ‖x‖ ‖y‖, le_max_of_le_left (norm_nonneg _), fun i => ?_⟩
  dsimp only
  rcases h (val x i) (val y i) with e|e
  · rw [e]; exact le_max_of_le_left (le x i)
  · rw [e]; exact le_max_of_le_right (le y i)

instance lattice : Lattice (El S) where
  le x y := ∀ i, val x i ≤ val y i
  le_refl _ _ := le_rfl
  le_trans _ _ _ a b i := (a i).trans (b i)
  le_antisymm _ _ a b := ext (fun i => le_antisymm (a i) (b i))
  sup x y := make S _ (S.sup (ok x) (ok y)) (bounded_maxmin x y max max_choice)
  inf x y := make S _ (S.inf (ok x) (ok y)) (bounded_maxmin x y min min_choice)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ a b i := max_le (a i) (b i)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ a b i := le_min (a i) (b i)

instance ordered : IsOrderedAddMonoid (El S) where
  add_le_add_left _ _ h x i := add_le_add_left (h i) (val x i)
  add_le_add_right _ _ h x i := add_le_add_right (h i) (val x i)

instance positive : PosSMulMono ℝ (El S) where
  smul_le_smul_of_nonneg_left _ hc _ _ h i := mul_le_mul_of_nonneg_left (h i) hc

@[simp] theorem sup (x y : El S) (i : I) : val (x ⊔ y) i = max (val x i) (val y i) := rfl
@[simp] theorem inf (x y : El S) (i : I) : val (x ⊓ y) i = min (val x i) (val y i) := rfl
@[simp] theorem modulus (x : El S) (i : I) : val |x| i = |val x i| := rfl

instance solid : HasSolidNorm (El S) where
  solid := by
    intro x y h
    exact bound x (norm_nonneg y) (fun i =>
      (show |val x i| ≤ |val y i| from h i).trans (le y i))

theorem isAM (S : Spec I) : BL.IsAMSpace (El S) := by
  intro x y hx hy
  refine le_antisymm (bound _ (le_max_of_le_left (norm_nonneg x)) (fun i => ?_))
    (max_le (norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg hx]; exact le_sup_left.trans (le_abs_self _)))
      (norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg hy]; exact le_sup_right.trans (le_abs_self _))))
  rw [sup, abs_of_nonneg (le_max_of_le_left (show 0 ≤ val x i from hx i))]
  exact max_le_max ((le_abs_self _).trans (le x i)) ((le_abs_self _).trans (le y i))

theorem closed (S : Spec I) : IsClosed (S.mod : Set (lp (fun _ : I => ℝ) ∞)) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hb (i : I) : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using! lp.norm_apply_le_norm ENNReal.top_ne_zero x i
  apply S.closed x.val ⟨_, norm_nonneg _, hb⟩
  intro δ hδ
  obtain ⟨g,hg,hxg⟩ := Metric.mem_closure_iff.mp hx δ hδ
  rw [dist_eq_norm] at hxg
  refine ⟨g.val,hg,fun i => ?_⟩
  exact le_trans (show |x i - g i| ≤ ‖x - g‖ by
    simpa only [Real.norm_eq_abs] using!
      lp.norm_apply_le_norm ENNReal.top_ne_zero (x-g) i) hxg.le

instance complete : CompleteSpace (El S) := IsClosed.completeSpace_coe (hs := closed S)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def op (S : Spec I) (C : ℝ) (hC : 0 ≤ C) (f : E → I → ℝ)
    (hadd : ∀ x y i, f (x+y) i = f x i + f y i)
    (hsmul : ∀ (c : ℝ) x i, f (c • x) i = c * f x i)
    (hg : ∀ x, S.ok (f x)) (hb : ∀ x i, |f x i| ≤ C * ‖x‖) : E →L[ℝ] El S :=
  let L : E →ₗ[ℝ] El S :=
    { toFun := fun x => make S (f x) (hg x) ⟨_,mul_nonneg hC (norm_nonneg _),hb x⟩
      map_add' := fun x y => ext (hadd x y)
      map_smul' := fun c x => ext (hsmul c x) }
  L.mkContinuous C fun x => bound _ (mul_nonneg hC (norm_nonneg _)) (hb x)

theorem op_bound (S : Spec I) (C : ℝ) (hC : 0 ≤ C) (f : E → I → ℝ)
    (hadd hsmul hg hb) : ‖op S C hC f hadd hsmul hg hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    bound _ (mul_nonneg hC (norm_nonneg _)) (hb x)

end El

def freeSpec (I : Type) : Spec I where
  ok := fun _ => True
  zero := trivial
  add := fun _ _ => trivial
  mul := fun _ _ _ => trivial
  sup := fun _ _ => trivial
  inf := fun _ _ => trivial
  closed := fun _ _ _ => trivial

abbrev B (I : Type) := El (freeSpec I)

end BL.CM
