import Lean_Code.Dyadic.Bands.Defs

/-! # The real Borel lattice modulo meagre sets on Baire space -/

open Filter Topology TopologicalSpace Set
noncomputable section
namespace BL.FX

abbrev D := ℕ × ℕ
abbrev Ω := ℕ → D
abbrev res := residual Ω
abbrev GermR := Germ res ℝ

instance resNeBot : NeBot res := by
  refine ⟨fun h => ?_⟩
  have he : (∅ : Set Ω) ∈ res := by rw [h]; simp
  exact (dense_of_mem_residual he).nonempty.ne_empty rfl

namespace Borel

def mk (u : Ω → ℝ) : GermR := Germ.ofFun u

def k (a : ℝ) : GermR := mk (fun _ => a)

theorem mk_le {u v : Ω → ℝ} : mk u ≤ mk v ↔ ∀ᶠ t in res, u t ≤ v t := Germ.coe_le

theorem k_le {a b : ℝ} : k a ≤ k b ↔ a ≤ b := Germ.const_le_iff

theorem mk_abs (u : Ω → ℝ) : |mk u| = mk (fun t => |u t|) := rfl

theorem k_zero : k 0 = 0 := rfl

theorem k_add (a b : ℝ) : k (a + b) = k a + k b := rfl

theorem k_smul (a b : ℝ) : k (a * b) = a • k b := rfl

theorem k_nonneg {b : ℝ} : 0 ≤ k b ↔ 0 ≤ b := k_le

instance : PosSMulMono ℝ GermR where
  smul_le_smul_of_nonneg_left a ha x y h := by
    induction x using Germ.inductionOn with
    | _ u =>
      induction y using Germ.inductionOn with
      | _ v =>
        change mk (fun t => a * u t) ≤ mk (fun t => a * v t)
        exact mk_le.mpr ((mk_le.mp h).mono fun _ ht => mul_le_mul_of_nonneg_left ht ha)

def bounded (g : GermR) : Prop := ∃ b : ℝ, |g| ≤ k b

def meas (g : GermR) : Prop := ∃ f : Ω → ℝ, Measurable f ∧ mk f = g

theorem bounded_of_le {x y z : GermR} (hx : bounded x) (hz : bounded z)
    (h : x ≤ y) (h' : y ≤ z) : bounded y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  refine ⟨max a b, abs_le'.mpr ⟨?_,?_⟩⟩
  · exact h'.trans ((le_abs_self z).trans (hb.trans (k_le.mpr (le_max_right ..))))
  · exact (neg_le_neg h).trans ((neg_le_abs x).trans (ha.trans (k_le.mpr (le_max_left ..))))

def sub : Submodule ℝ GermR where
  carrier := {g | meas g ∧ bounded g}
  zero_mem' := ⟨⟨fun _ => 0, measurable_const, rfl⟩,0,by rw [abs_zero,k_zero]⟩
  add_mem' := by
    rintro _ _ ⟨⟨f,hf,rfl⟩,a,ha⟩ ⟨⟨g,hg,rfl⟩,b,hb⟩
    exact ⟨⟨f+g,hf.add hg,rfl⟩,a+b,(abs_add_le ..).trans (add_le_add ha hb)⟩
  smul_mem' := by
    rintro c _ ⟨⟨f,hf,rfl⟩,a,ha⟩
    refine ⟨⟨c • f,measurable_const.smul hf,rfl⟩,|c| * a,?_⟩
    change |mk (fun t => c * f t)| ≤ _
    rw [mk_abs]
    rw [mk_abs] at ha
    apply mk_le.mpr
    filter_upwards [mk_le.mp ha] with t ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem sup_mem (x y : GermR) (hx : x ∈ sub) (hy : y ∈ sub) : x ⊔ y ∈ sub := by
  obtain ⟨⟨f,hf,rfl⟩,a,ha⟩ := hx
  obtain ⟨⟨g,hg,rfl⟩,b,hb⟩ := hy
  refine ⟨⟨f ⊔ g,hf.sup hg,rfl⟩,max a b,abs_le'.mpr ⟨?_,?_⟩⟩
  · exact sup_le ((le_abs_self _).trans (ha.trans (k_le.mpr (le_max_left ..))))
      ((le_abs_self _).trans (hb.trans (k_le.mpr (le_max_right ..))))
  · exact (neg_le_neg le_sup_left).trans
      ((neg_le_abs _).trans (ha.trans (k_le.mpr (le_max_left ..))))

theorem inf_mem (x y : GermR) (hx : x ∈ sub) (hy : y ∈ sub) : x ⊓ y ∈ sub := by
  have h := sub.neg_mem (sup_mem _ _ (sub.neg_mem hx) (sub.neg_mem hy))
  simpa only [neg_sup, neg_neg] using h

end Borel

open Borel

def X := ↥Borel.sub

namespace X
instance : AddCommGroup X := inferInstanceAs (AddCommGroup ↥Borel.sub)
instance : Module ℝ X := inferInstanceAs (Module ℝ ↥Borel.sub)
instance : Lattice X := Subtype.lattice (P := fun x => x ∈ Borel.sub) Borel.sup_mem Borel.inf_mem

def val (x : X) : GermR := (show ↥Borel.sub from x).val

theorem mem (x : X) : x.val ∈ Borel.sub := (show ↥Borel.sub from x).property

def ofG (g : GermR) (h : g ∈ Borel.sub) : X := (show ↥Borel.sub from ⟨g,h⟩)

@[ext] theorem ext {x y : X} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp] theorem val_ofG (g h) : (ofG g h).val = g := rfl
@[simp] theorem val_zero : (0 : X).val = 0 := rfl
@[simp] theorem val_add (x y : X) : (x+y).val = x.val+y.val := rfl
@[simp] theorem val_sub (x y : X) : (x-y).val = x.val-y.val := rfl
@[simp] theorem val_neg (x : X) : (-x).val = -x.val := rfl
@[simp] theorem val_smul (a : ℝ) (x : X) : (a • x).val = a • x.val := rfl
@[simp] theorem val_abs (x : X) : (|x|).val = |x.val| := rfl
@[simp] theorem val_sum {I : Type*} (s : Finset I) (f : I → X) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (show X →ₗ[ℝ] GermR from Borel.sub.subtype) _ _

theorem le_iff {x y : X} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

instance : IsOrderedAddMonoid X where
  add_le_add_left x y h z := add_le_add_left (show x.val ≤ y.val from h) z.val

instance : PosSMulMono ℝ X where
  smul_le_smul_of_nonneg_left a ha x y h :=
    show a • x.val ≤ a • y.val from smul_le_smul_of_nonneg_left (show x.val ≤ y.val from h) ha

def rep (x : X) : Ω → ℝ := x.mem.1.choose

theorem meas_rep (x : X) : Measurable x.rep := x.mem.1.choose_spec.1

theorem mk_rep (x : X) : mk x.rep = x.val := x.mem.1.choose_spec.2

theorem le_rep {x y : X} : x ≤ y ↔ ∀ᶠ t in res, x.rep t ≤ y.rep t := by
  rw [le_iff, ← mk_rep x, ← mk_rep y, mk_le]

def unit : X := ofG (k 1) ⟨⟨_,measurable_const,rfl⟩,1,by
  rw [abs_of_nonneg (k_nonneg.mpr zero_le_one)]⟩

@[simp] theorem val_unit : unit.val = k 1 := rfl

@[simp] theorem val_cunit (b : ℝ) : (b • unit).val = k b := by
  rw [val_smul, val_unit, ← k_smul, mul_one]

theorem unit_nonneg : 0 ≤ unit := k_nonneg.mpr zero_le_one

theorem cunit_le {b c : ℝ} : b • unit ≤ c • unit ↔ b ≤ c := by
  rw [le_iff,val_cunit,val_cunit,k_le]

def bounds (x : X) := {b : ℝ | |x.val| ≤ k b}

theorem nonempty_bounds (x : X) : x.bounds.Nonempty := x.mem.2

theorem glb_bounds (x : X) : IsGLB x.bounds (sInf x.bounds) :=
  isGLB_csInf x.nonempty_bounds ⟨0,fun _ hb => k_nonneg.mp ((abs_nonneg x.val).trans hb)⟩

theorem attained (x : X) : |x.val| ≤ k (sInf x.bounds) := by
  let L := sInf x.bounds
  have hp (q : ℚ) : ∀ᶠ t in res, |x.rep t| ≤ (q : ℝ) ∨ (q : ℝ) ≤ L := by
    rcases le_or_gt (q : ℝ) L with h | h
    · exact Eventually.of_forall fun _ => Or.inr h
    obtain ⟨b,hb,_,hlt⟩ := x.glb_bounds.exists_between h
    have hu : |x.val| ≤ k (q : ℝ) := le_trans hb (k_le.mpr hlt.le)
    rw [← mk_rep x,mk_abs] at hu
    exact (mk_le.mp hu).mono fun _ ht => Or.inl ht
  rw [← mk_rep x,mk_abs]
  apply mk_le.mpr
  filter_upwards [eventually_countable_forall.mpr hp] with t ht
  exact le_of_forall_rat_lt_imp_le fun q hq => (ht q).resolve_left (not_le.mpr hq)

def groupNorm : AddGroupNorm X where
  toFun x := sInf x.bounds
  map_zero' := by
    apply le_antisymm
    · exact (glb_bounds _).1 (show |(0 : X).val| ≤ k 0 by rw [val_zero,abs_zero,k_zero])
    exact k_nonneg.mp ((abs_nonneg _).trans (attained _))
  add_le' x y := (glb_bounds _).1
    (show |x.val + y.val| ≤ k _ from (abs_add_le ..).trans (add_le_add x.attained y.attained))
  neg' x := by simp only [bounds,val_neg,abs_neg]
  eq_zero_of_map_eq_zero' x h := by
    have hx := x.attained
    rw [h,k_zero] at hx
    exact ext (le_antisymm ((le_abs_self _).trans hx) (neg_nonpos.mp ((neg_le_abs _).trans hx)))

instance : NormedAddCommGroup X := groupNorm.toNormedAddCommGroup

theorem norm_le_germ {x : X} {b : ℝ} : ‖x‖ ≤ b ↔ |x.val| ≤ k b :=
  ⟨fun h => x.attained.trans (k_le.mpr h),fun h => (glb_bounds _).1 h⟩

theorem norm_le {x : X} {b : ℝ} : ‖x‖ ≤ b ↔ |x| ≤ b • unit := by
  rw [le_iff,val_abs,val_cunit,norm_le_germ]

theorem norm_rep {x : X} {b : ℝ} : ‖x‖ ≤ b ↔ ∀ᶠ t in res, |x.rep t| ≤ b := by
  rw [norm_le_germ,← mk_rep x,mk_abs]
  exact mk_le

theorem bound (x : X) : |x| ≤ ‖x‖ • unit := norm_le.mp le_rfl

instance : NormedSpace ℝ X where
  norm_smul_le a x := by
    rw [norm_le_germ,val_smul,← mk_rep x]
    change |mk (fun t => a * x.rep t)| ≤ _
    rw [mk_abs]
    apply mk_le.mpr
    filter_upwards [norm_rep.mp (le_refl ‖x‖)] with t ht
    change |a * x.rep t| ≤ ‖a‖ * ‖x‖
    rw [abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

instance : HasSolidNorm X where
  solid _ y h := norm_le.mpr (h.trans y.bound)

@[simp] theorem norm_unit : ‖unit‖ = 1 := by
  have h (b : ℝ) : ‖unit‖ ≤ b ↔ 1 ≤ b := by
    rw [norm_le,abs_of_nonneg unit_nonneg]
    simpa only [one_smul] using (cunit_le (b := 1) (c := b))
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end X
end BL.FX
