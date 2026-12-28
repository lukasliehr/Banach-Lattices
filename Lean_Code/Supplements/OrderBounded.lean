import Lean_Code.Core.Order
import Lean_Code.Free.Upgrade.Majorant

/-!
# An order bound on a factorization gives an AM-space factorization

Work with the entire principal ideal, including its order-unit norm.
The same construction works for the zero unit.
-/

open Filter Topology
noncomputable section
namespace BL.Q1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

abbrev PositiveUnit (X : Type*) [Zero X] [LE X] := {u : X // 0 ≤ u}

def bounds (u : PositiveUnit X) (x : X) := {a : ℝ | 0 ≤ a ∧ |x| ≤ a • u.val}

def principal (u : PositiveUnit X) : Submodule ℝ X where
  carrier := {x | (bounds u x).Nonempty}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨a+b,add_nonneg ha hb,(abs_add_le ..).trans
      ((add_le_add hx hy).trans_eq (add_smul a b u.val).symm)⟩
  smul_mem' := by
    rintro c x ⟨a,ha,hx⟩
    refine ⟨|c| * a, mul_nonneg (abs_nonneg _) ha, ?_⟩
    rw [mul_smul]
    exact (F1.Upgrade.abs_smul_le _ _).trans (smul_le_smul_of_nonneg_left hx (abs_nonneg _))

def UnitIdeal (u : PositiveUnit X) := ↥(principal u)

namespace UnitIdeal
variable {u : PositiveUnit X}

instance : AddCommGroup (UnitIdeal u) := inferInstanceAs (AddCommGroup ↥(principal u))
instance : Module ℝ (UnitIdeal u) := inferInstanceAs (Module ℝ ↥(principal u))

def val (x : UnitIdeal u) : X := (show ↥(principal u) from x).val

theorem member (x : UnitIdeal u) : (bounds u x.val).Nonempty :=
  (show ↥(principal u) from x).property

@[ext] theorem ext {x y : UnitIdeal u} (h : x.val = y.val) : x = y := Subtype.ext h

def mk (u : PositiveUnit X) (x : X) (hx : x ∈ principal u) : UnitIdeal u :=
  (show ↥(principal u) from ⟨x,hx⟩)

theorem mem_abs {x : X} (hx : x ∈ principal u) : |x| ∈ principal u := by
  obtain ⟨a,ha,h⟩ := hx
  exact ⟨a,ha,by rw [abs_abs]; exact h⟩

instance : Lattice (UnitIdeal u) := by
  refine Subtype.lattice (P := fun x => x ∈ principal u) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact (principal u).smul_mem _ ((principal u).add_mem ((principal u).add_mem hx hy)
      (mem_abs ((principal u).sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact (principal u).smul_mem _ ((principal u).sub_mem ((principal u).add_mem hx hy)
      (mem_abs ((principal u).sub_mem hy hx)))

instance : IsOrderedAddMonoid (UnitIdeal u) where
  add_le_add_left x y h z := add_le_add_left (show x.val ≤ y.val from h) z.val

instance : PosSMulMono ℝ (UnitIdeal u) where
  smul_le_smul_of_nonneg_left t ht x y h := show t • x.val ≤ t • y.val from
    smul_le_smul_of_nonneg_left (show x.val ≤ y.val from h) ht

def size (x : UnitIdeal u) := sInf (bounds u x.val)

theorem glb (x : UnitIdeal u) : IsGLB (bounds u x.val) (size x) :=
  isGLB_csInf x.member ⟨0,fun _ h => h.1⟩

variable [HasSolidNorm X]

theorem size_mem (x : UnitIdeal u) : size x ∈ bounds u x.val := by
  have hc : IsClosed (bounds u x.val) :=
    isClosed_Ici.inter (isClosed_le continuous_const (continuous_id.smul continuous_const))
  exact hc.closure_eq ▸ (glb x).mem_closure x.member


theorem size_mono {x y : UnitIdeal u} (h : |x| ≤ |y|) : size x ≤ size y :=
  (glb x).1 ⟨y.size_mem.1,(show |x.val| ≤ |y.val| from h).trans y.size_mem.2⟩

def idealNorm : AddGroupNorm (UnitIdeal u) where
  toFun := size
  map_zero' := le_antisymm ((glb _).1 ⟨le_rfl,by rw [show val (0 : UnitIdeal u) = 0 from rfl,
    abs_zero,zero_smul]⟩) (size_mem _).1
  add_le' x y := by
    refine (glb _).1 ⟨add_nonneg x.size_mem.1 y.size_mem.1, ?_⟩
    rw [add_smul]
    exact (abs_add_le x.val y.val).trans (add_le_add x.size_mem.2 y.size_mem.2)
  neg' x := le_antisymm (size_mono (abs_neg _).le) (size_mono (abs_neg _).ge)
  eq_zero_of_map_eq_zero' x h := by
    apply ext
    have hh := x.size_mem.2
    change size x = 0 at h
    rw [h,zero_smul] at hh
    exact le_antisymm ((le_abs_self _).trans hh) (neg_nonpos.mp ((neg_le_abs _).trans hh))

instance : NormedAddCommGroup (UnitIdeal u) := idealNorm.toNormedAddCommGroup

instance : NormedSpace ℝ (UnitIdeal u) where
  norm_smul_le c x := by
    rw [Real.norm_eq_abs]
    refine (glb _).1 ⟨mul_nonneg (abs_nonneg _) x.size_mem.1, ?_⟩
    rw [mul_smul]
    exact (F1.Upgrade.abs_smul_le c x.val).trans
      (smul_le_smul_of_nonneg_left x.size_mem.2 (abs_nonneg _))

instance : HasSolidNorm (UnitIdeal u) := ⟨fun _ _ h => size_mono h⟩

theorem unit_bound (x : UnitIdeal u) : |x.val| ≤ ‖x‖ • u.val := x.size_mem.2

omit [HasSolidNorm X] in
theorem grow {a b : ℝ} (h : a ≤ b) : a • u.val ≤ b • u.val := by
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr h) u.property

theorem norm_le {x : UnitIdeal u} {r : ℝ} (hr : 0 ≤ r) (h : |x.val| ≤ r • u.val) :
    ‖x‖ ≤ r := (glb x).1 ⟨hr,h⟩

theorem am (u : PositiveUnit X) : IsAMSpace (UnitIdeal u) := by
  intro x y hx hy
  refine le_antisymm (norm_le ((norm_nonneg x).trans (le_max_left _ _)) ?_) ?_
  · have hn : 0 ≤ (x ⊔ y).val := hx.trans le_sup_left
    rw [abs_of_nonneg hn]
    exact sup_le ((le_abs_self _).trans (x.unit_bound.trans (grow (le_max_left _ _))))
      ((le_abs_self _).trans (y.unit_bound.trans (grow (le_max_right _ _))))
  · exact max_le (norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans le_sup_left)]; exact le_sup_left))
      (norm_le_norm_of_abs_le_abs (by
        rw [abs_of_nonneg hy,abs_of_nonneg (hx.trans le_sup_left)]; exact le_sup_right))

theorem val_bound (x : UnitIdeal u) : ‖x.val‖ ≤ ‖u.val‖ * ‖x‖ := by
  refine (norm_le_norm_of_abs_le_abs (x.unit_bound.trans (le_abs_self _))).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]

def incl (u : PositiveUnit X) : UnitIdeal u →L[ℝ] X :=
  LinearMap.mkContinuous (principal u).subtype ‖u.val‖ (fun x => val_bound x)


instance [CompleteSpace X] : CompleteSpace (UnitIdeal u) := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete ((incl u).lipschitz.cauchySeq_comp hv)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, |(v n).val - x| ≤ ε • u.val := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh := (tendsto_const_nhds (x := (v n).val)).sub hx
    refine le_of_tendsto (hh.sup_nhds hh.neg) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hd := hN n hn m hm
    rw [dist_eq_norm] at hd
    exact (unit_bound (v n - v m)).trans (grow hd.le)
  obtain ⟨n,hn⟩ := (he 1 one_pos).exists
  have hm : x ∈ principal u := by
    have h := (principal u).sub_mem (show (v n).val ∈ principal u from (v n).member)
      (show (v n).val - x ∈ principal u from ⟨1,zero_le_one,hn⟩)
    simpa only [sub_sub_cancel] using h
  refine ⟨mk u x hm, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [he (ε / 2) (by positivity)] with m h
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_le (by positivity) h) (half_lt_self hε)

end UnitIdeal


universe u v

/-- An order-bounded image of the unit ball yields a controlled
factorization through a complete AM-space in the same universe as X. -/
theorem orderBounded {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (T : E →L[ℝ] Y) (R : Y →L[ℝ] E) (hid : ∀ x, R (T x) = x)
    (u : Y) (hu : 0 ≤ u) (hb : ∀ x : E, ‖x‖ ≤ 1 → |T x| ≤ u) :
    ∃ (Z : Type v) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : CompleteSpace Z)
      (_ : Lattice Z) (_ : IsOrderedAddMonoid Z) (_ : PosSMulMono ℝ Z) (_ : HasSolidNorm Z)
      (A : E →L[ℝ] Z) (B : Z →L[ℝ] E),
      IsAMSpace Z ∧ (∀ x, B (A x) = x) ∧ ‖A‖ * ‖B‖ ≤ ‖R‖ * ‖u‖ := by
  let w : PositiveUnit Y := ⟨u,hu⟩
  have he (x : E) : |T x| ≤ ‖x‖ • u := by
    by_cases h : x = 0
    · simp [h]
    have hn := (norm_pos_iff.mpr h).ne'
    have h' := hb (‖x‖⁻¹ • x) (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn])
    have he' : ‖x‖ • T (‖x‖⁻¹ • x) = T x := by rw [← map_smul,smul_inv_smul₀ hn]
    have hl := F1.Upgrade.abs_smul_le ‖x‖ (T (‖x‖⁻¹ • x))
    rw [he',abs_of_nonneg (norm_nonneg _)] at hl
    exact hl.trans (smul_le_smul_of_nonneg_left h' (norm_nonneg _))
  let J : E →ₗ[ℝ] UnitIdeal w := {
    toFun x := UnitIdeal.mk w (T x) ⟨‖x‖,norm_nonneg _,he x⟩
    map_add' x y := UnitIdeal.ext (map_add T x y)
    map_smul' t x := UnitIdeal.ext (map_smul T t x) }
  have hj (x) : ‖J x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact UnitIdeal.norm_le (norm_nonneg _) (he x)
  let A := J.mkContinuous 1 hj
  let B := R.comp (UnitIdeal.incl w)
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one hj
  have hB : ‖B‖ ≤ ‖R‖ * ‖u‖ := by
    refine (R.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (UnitIdeal.incl w).opNorm_le_bound (norm_nonneg _) UnitIdeal.val_bound
  exact ⟨UnitIdeal w,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,A,B,UnitIdeal.am w,hid,
    (mul_le_of_le_one_left (norm_nonneg _) hA).trans hB⟩

end BL.Q1
