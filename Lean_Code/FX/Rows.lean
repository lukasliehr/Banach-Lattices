import Lean_Code.FX.Action
import Lean_Code.FX.Grid
import Lean_Code.FX.Product
import Lean_Code.Core.Signs

/-! # Finite comparison norms on a linear hypergraph -/

open Filter Topology Set
noncomputable section
namespace BL.FX

structure Rows (I : Type) where
  G : Grid I
  act : G.E → I → Action

namespace Rows

variable {I : Type} (R : Rows I)

abbrev Y := Bnd (fun _ : R.G.V => X)
def Space := R.Y

namespace Space

instance : AddCommGroup R.Space := inferInstanceAs (AddCommGroup R.Y)
instance : Module ℝ R.Space := inferInstanceAs (Module ℝ R.Y)
instance : Lattice R.Space := inferInstanceAs (Lattice R.Y)
instance : IsOrderedAddMonoid R.Space := inferInstanceAs (IsOrderedAddMonoid R.Y)
instance : PosSMulMono ℝ R.Space := inferInstanceAs (PosSMulMono ℝ R.Y)

variable {R}

def val (x : R.Space) : R.Y := x
def ofVal (x : R.Y) : R.Space := x
def co (x : R.Space) (v : R.G.V) : X := x.val.get v

@[ext] theorem ext {x y : R.Space} (h : ∀ v, x.co v = y.co v) : x = y := Bnd.ext h

theorem le_iff {x y : R.Space} : x ≤ y ↔ ∀ v, x.co v ≤ y.co v := Iff.rfl
theorem val_le {x y : R.Space} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] theorem val_ofVal (x : R.Y) : (ofVal x).val = x := rfl
@[simp] theorem ofVal_val (x : R.Space) : ofVal x.val = x := rfl
@[simp] theorem co_ofVal (x : R.Y) (v) : (ofVal x).co v = x.get v := rfl
@[simp] theorem co_zero (v : R.G.V) : (0 : R.Space).co v = 0 := rfl
@[simp] theorem co_add (x y : R.Space) (v) : (x+y).co v = x.co v + y.co v := rfl
@[simp] theorem co_sub (x y : R.Space) (v) : (x-y).co v = x.co v - y.co v := rfl
@[simp] theorem co_neg (x : R.Space) (v) : (-x).co v = -x.co v := rfl
@[simp] theorem co_smul (t : ℝ) (x : R.Space) (v) : (t • x).co v = t • x.co v := rfl
@[simp] theorem co_abs (x : R.Space) (v) : (|x|).co v = |x.co v| := rfl
@[simp] theorem val_zero : (0 : R.Space).val = 0 := rfl
@[simp] theorem val_add (x y : R.Space) : (x+y).val = x.val+y.val := rfl
@[simp] theorem val_sub (x y : R.Space) : (x-y).val = x.val-y.val := rfl
@[simp] theorem val_neg (x : R.Space) : (-x).val = -x.val := rfl
@[simp] theorem val_smul (t : ℝ) (x : R.Space) : (t • x).val = t • x.val := rfl

variable [Fintype I]

def row (x : R.Space) (a : R.G.E) : X :=
  ∑ i, X.pull (R.act a i) |x.co (R.G.atV a i)|

theorem row_nonneg (x : R.Space) (a) : 0 ≤ x.row a := by
  apply Finset.sum_nonneg
  exact fun i _ => (X.pull_mono (R.act a i)) (abs_nonneg _)

theorem row_add (x y : R.Space) (a) : (x+y).row a ≤ x.row a + y.row a := by
  unfold row
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [co_add, ← X.pull_add]
  exact X.pull_mono _ (abs_add_le ..)

theorem norm_row (x : R.Space) (a) : ‖x.row a‖ ≤ Fintype.card I * ‖x.val‖ := by
  unfold row
  refine (norm_sum_le ..).trans ?_
  have h (i : I) := (X.pull_norm_le (R.act a i) |x.co (R.G.atV a i)|).trans
    ((norm_abs_eq_norm _).le.trans (x.val.norm_get _))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

def tests (x : R.Space) : Set ℝ := insert ‖x.val‖ (range fun a => ‖x.row a‖)

variable [Nonempty I]

theorem width : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)

theorem upper (x : R.Space) : Fintype.card I * ‖x.val‖ ∈ upperBounds x.tests := by
  rintro _ (rfl | ⟨a,rfl⟩)
  · exact le_mul_of_one_le_left (norm_nonneg _) width
  exact x.norm_row a

theorem lub (x : R.Space) : IsLUB x.tests (sSup x.tests) :=
  isLUB_csSup ⟨_,mem_insert _ _⟩ ⟨_,x.upper⟩

theorem val_le_sup (x : R.Space) : ‖x.val‖ ≤ sSup x.tests := x.lub.1 (mem_insert _ _)

theorem row_le_sup (x : R.Space) (a) : ‖x.row a‖ ≤ sSup x.tests :=
  x.lub.1 (mem_insert_of_mem _ (mem_range_self a))

theorem sup_le {x : R.Space} {b : ℝ} (hv : ‖x.val‖ ≤ b) (hr : ∀ a, ‖x.row a‖ ≤ b) :
    sSup x.tests ≤ b := by
  apply x.lub.2
  rintro _ (rfl | ⟨a,rfl⟩)
  · exact hv
  exact hr a

theorem sup_le_of_abs {x y : R.Space} (h : |x| ≤ |y|) : sSup x.tests ≤ sSup y.tests := by
  apply sup_le ((norm_le_norm_of_abs_le_abs (show |x.val| ≤ |y.val| from h)).trans y.val_le_sup)
  intro a
  refine (norm_mono (x.row_nonneg a) ?_).trans (y.row_le_sup a)
  exact Finset.sum_le_sum fun i _ => X.pull_mono _ (le_iff.mp h _)

def groupNorm (R : Rows I) : AddGroupNorm R.Space where
  toFun x := sSup x.tests
  map_zero' := by
    refine le_antisymm (sup_le (by simp) ?_) ((norm_nonneg _).trans (val_le_sup _))
    intro a
    simp [row]
  add_le' x y := by
    apply sup_le ((norm_add_le ..).trans (add_le_add x.val_le_sup y.val_le_sup))
    intro a
    exact (norm_mono ((x+y).row_nonneg _) (x.row_add y a)).trans
      ((norm_add_le ..).trans (add_le_add (x.row_le_sup a) (y.row_le_sup a)))
  neg' x := le_antisymm (sup_le_of_abs (abs_neg _).le) (sup_le_of_abs (abs_neg _).ge)
  eq_zero_of_map_eq_zero' x h := by
    have hu := x.val_le_sup
    rw [h] at hu
    exact congrArg ofVal (norm_le_zero_iff.mp hu)

instance : NormedAddCommGroup R.Space := (groupNorm R).toNormedAddCommGroup

instance : NormedSpace ℝ R.Space where
  norm_smul_le t x := by
    apply sup_le
    · rw [val_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left x.val_le_sup (norm_nonneg _)
    intro a
    have h : (t • x).row a = |t| • x.row a := by
      simp only [row,co_smul,Q7.smul_modulus,X.pull_smul,Finset.smul_sum]
    rw [h,norm_smul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (x.row_le_sup a) (abs_nonneg _)

instance : HasSolidNorm R.Space := ⟨fun _ _ h => sup_le_of_abs h⟩

theorem norm_val (x : R.Space) : ‖x.val‖ ≤ ‖x‖ := x.val_le_sup
theorem norm_upper (x : R.Space) : ‖x‖ ≤ Fintype.card I * ‖x.val‖ := x.lub.2 x.upper
theorem norm_co (x : R.Space) (v) : ‖x.co v‖ ≤ ‖x‖ := (x.val.norm_get v).trans x.norm_val
theorem row_le (x : R.Space) (a) : ‖x.row a‖ ≤ ‖x‖ := x.row_le_sup a

theorem norm_le {x : R.Space} {b : ℝ} (hb : 0 ≤ b) (hv : ∀ v, ‖x.co v‖ ≤ b)
    (hr : ∀ a, ‖x.row a‖ ≤ b) : ‖x‖ ≤ b := sup_le (Bnd.norm_le hb hv) hr

omit [Fintype I] [Nonempty I] in
theorem dc (R : Rows I) : BL.IsDedekindComplete R.Space :=
  Bnd.dc (fun _ => X.dc)

instance : CompleteSpace R.Space := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hc : CauchySeq (fun n => (f n).val) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h := hN m hm n hn
    rw [dist_eq_norm] at h
    exact ((f m - f n).norm_val).trans_lt h
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ofVal x,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hp : (0 : ℝ) < Fintype.card I := zero_lt_one.trans_le width
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx (ε / Fintype.card I) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  apply ((f n - ofVal x).norm_upper).trans_lt
  rw [val_sub,val_ofVal,← dist_eq_norm,mul_comm]
  exact (lt_div_iff₀ hp).mp (hN n hn)

end Space
end Rows
end BL.FX
