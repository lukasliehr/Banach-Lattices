import Lean_Code.Dyadic.Space.Tests

/-! # The normed lattice of integrable functions with uniformly bounded tests -/

open MeasureTheory Finset
noncomputable section
namespace BL.Q8.Spec

def Space (P : Spec) := ↥(P.finite)

namespace Space

variable {P : Spec}

instance : AddCommGroup P.Space := inferInstanceAs (AddCommGroup ↥(P.finite))
instance : Module ℝ P.Space := inferInstanceAs (Module ℝ ↥(P.finite))

def val (x : P.Space) : IntegrableSpace := (show ↥P.finite from x).val

theorem member (x : P.Space) : x.val ∈ P.finite :=
  (show ↥P.finite from x).property

@[ext] theorem ext {x y : P.Space} (h : x.val = y.val) : x = y := Subtype.ext h

def mk (P : Spec) (x : IntegrableSpace) (h : x ∈ P.finite) : P.Space :=
  (show ↥P.finite from ⟨x,h⟩)

@[simp] theorem mk_val (x : IntegrableSpace) (h : x ∈ P.finite) : (mk P x h).val = x := rfl
@[simp] theorem val_zero : (0 : P.Space).val = 0 := rfl
@[simp] theorem val_add (x y : P.Space) : (x+y).val = x.val+y.val := rfl
@[simp] theorem val_sub (x y : P.Space) : (x-y).val = x.val-y.val := rfl
@[simp] theorem val_neg (x : P.Space) : (-x).val = -x.val := rfl
@[simp] theorem val_smul (t : ℝ) (x : P.Space) : (t • x).val = t • x.val := rfl
@[simp] theorem val_sum {I : Type*} (s : Finset I) (x : I → P.Space) :
    (∑ i ∈ s, x i).val = ∑ i ∈ s, (x i).val :=
  map_sum (show P.Space →ₗ[ℝ] IntegrableSpace from P.finite.subtype) _ _

instance : Lattice P.Space := by
  refine Subtype.lattice (P := fun x => x ∈ P.finite) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact P.finite.smul_mem _ (P.finite.add_mem (P.finite.add_mem hx hy)
      (P.mem_abs (P.finite.sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact P.finite.smul_mem _ (P.finite.sub_mem (P.finite.add_mem hx hy)
      (P.mem_abs (P.finite.sub_mem hy hx)))

instance : IsOrderedAddMonoid P.Space where
  add_le_add_left x y h z := add_le_add_left (show x.val ≤ y.val from h) z.val

instance : PosSMulMono ℝ P.Space where
  smul_le_smul_of_nonneg_left t ha x y h :=
    show t • x.val ≤ t • y.val from
    smul_le_smul_of_nonneg_left (show x.val ≤ y.val from h) ha

theorem le_iff (x y : P.Space) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp] theorem val_abs (x : P.Space) : (|x|).val = |x.val| := rfl
@[simp] theorem val_sup (x y : P.Space) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : P.Space) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_posPart (x : P.Space) : (x⁺).val = x.val⁺ := rfl

def values (x : P.Space) :=
  {v : ℝ | ∃ (s : Finset Cell) (f : P.Pick), test s (P.row x.val f) = v}

theorem values_lub (x : P.Space) : IsLUB x.values (sSup x.values) := by
  obtain ⟨M,hM⟩ := x.member
  exact isLUB_csSup ⟨_, ∅, Classical.arbitrary P.Pick, rfl⟩
    ⟨M, by rintro _ ⟨s,f,rfl⟩; exact hM s f⟩

theorem bounded_sup (x : P.Space) : P.Bounded x.val (sSup x.values) :=
  fun s f => x.values_lub.1 ⟨s,f,rfl⟩

theorem sup_le {x : P.Space} {M : ℝ} (h : P.Bounded x.val M) : sSup x.values ≤ M :=
  x.values_lub.2 (by rintro _ ⟨s,f,rfl⟩; exact h s f)

def spaceNorm : AddGroupNorm P.Space where
  toFun x := sSup x.values
  map_zero' := by
    refine le_antisymm (sup_le (x := 0) P.zero_bound) ?_
    exact (test_nonneg _ _).trans ((0 : P.Space).bounded_sup ∅ (Classical.arbitrary P.Pick))
  add_le' x y := sup_le (x.bounded_sup.add y.bounded_sup)
  neg' x := le_antisymm (sup_le (x.bounded_sup.mono (abs_neg _).le))
    (sup_le ((-x).bounded_sup.mono (abs_neg _).ge))
  eq_zero_of_map_eq_zero' x h := by
    apply ext
    have hh := P.l1_le x.bounded_sup
    change sSup x.values = 0 at h
    rw [h, mul_zero] at hh
    exact norm_le_zero_iff.mp hh

instance : NormedAddCommGroup P.Space := spaceNorm.toNormedAddCommGroup

instance : NormedSpace ℝ P.Space where
  norm_smul_le t x := by rw [Real.norm_eq_abs]; exact sup_le (x.bounded_sup.smul t)

instance : HasSolidNorm P.Space :=
  ⟨fun _ y h => sup_le (y.bounded_sup.mono h)⟩

theorem bounded (x : P.Space) : P.Bounded x.val ‖x‖ := x.bounded_sup

theorem norm_le {x : P.Space} {M : ℝ} (h : P.Bounded x.val M) : ‖x‖ ≤ M := sup_le h

theorem val_le (x : P.Space) : ‖x.val‖ ≤ 2 * ‖x‖ := P.l1_le x.bounded

def toL1 (P : Spec) : P.Space →L[ℝ] IntegrableSpace :=
  LinearMap.mkContinuous P.finite.subtype 2 (fun x => val_le x)

@[simp] theorem toL1_apply (x : P.Space) : toL1 P x = x.val := rfl

end Space
end BL.Q8.Spec
