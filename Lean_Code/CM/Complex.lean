import Lean_Code.CM.Complex.Orbit
import Lean_Code.CM.Complex.Modulus
import Lean_Code.CM.Main

/-!
# Complex Calderón–Mityagin nonuniformity

We use the same real AM-spaces as in the real counterexample, and their
complexifications with the supremum-of-real-parts norm. The order and
the modulus take values in the distinguished real parts.
-/

open Filter Topology Set
noncomputable section

namespace BL.CM

namespace Cx

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y)

lemma proper (h : ∃ y : Y, y ∉ closure (range ι)) :
    ∃ z, z ∉ closure (range (extend ι)) := by
  obtain ⟨y,hy⟩ := h
  have hr : MapsTo (re Y) (range (extend ι)) (range ι) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨re X x,rfl⟩
  refine ⟨embed Y y, fun hcl => hy ?_⟩
  simpa only [re_embed] using hr.closure (re Y).continuous hcl

/-- Uniformity for the complex-linear realization problem. -/
def UniformC : Prop :=
  ∃ C : ℝ, ∀ z w : Cx Y, (∀ t : ℝ, 0 < t → KC ι t w ≤ KC ι t z) →
    ∃ U V, SendsC ι z w U V ∧ max ‖U‖ ‖V‖ ≤ C

theorem not_uniform (h : CostC ι) : ¬ UniformC ι := by
  rintro ⟨C,hC⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (max (100*C) 0)
  have hp : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm' : 0 < m := by exact_mod_cast hp
  obtain ⟨x,y,hk,hh⟩ := h m hm'
  obtain ⟨U,V,hs,hu⟩ := hC _ _ (fun t ht => (hk t ht).le)
  linarith [(le_max_left _ _).trans_lt hm,hh U V hs]

variable [Lattice X] [IsOrderedAddMonoid X] [Lattice Y] [IsOrderedAddMonoid Y]

/-- Order properties of the real parts and their complex inclusion.
The modulus is the supremum of rotated real parts, and the norm of
that supremum is the complex norm. -/
def Geometry : Prop :=
  BL.IsAMSpace X ∧ BL.IsAMSpace Y ∧
  Function.Injective ι ∧ ‖ι‖ ≤ 1 ∧ (∀ x, ι |x| = |ι x|) ∧ BL.IsLatticeIdeal ι.range ∧
  (∀ y : Y, 0 < y → ∃ x : X, 0 < ι x ∧ ι x ≤ y) ∧
  (∃ x : X, BL.Q3.WeakUnit (ι x)) ∧ (∃ y : Y, y ∉ closure (range ι)) ∧
  CompleteSpace (Cx X) ∧ CompleteSpace (Cx Y) ∧
  (∀ z : Cx X, ∃ m : X, IsModulus z m ∧ ‖m‖ = ‖z‖) ∧
  (∀ z : Cx Y, ∃ m : Y, IsModulus z m ∧ ‖m‖ = ‖z‖) ∧
  Function.Injective (extend ι) ∧ ‖extend ι‖ ≤ 1 ∧ (∃ z, z ∉ closure (range (extend ι))) ∧
  (∀ z m n, IsModulus z m → IsModulus (extend ι z) n → ι m = n) ∧
  (∀ z m u, IsModulus z m → m ≤ ι u → z ∈ range (extend ι))

theorem geometry [CompleteSpace X] [CompleteSpace Y] [HasSolidNorm X] [HasSolidNorm Y]
    (hx : BL.IsAMSpace X) (hy : BL.IsAMSpace Y)
    (hi : Function.Injective ι) (hn : ‖ι‖ ≤ 1) (ha : ∀ x, ι |x| = |ι x|)
    (hI : BL.IsLatticeIdeal ι.range)
    (hd : ∀ y : Y, 0 < y → ∃ x : X, 0 < ι x ∧ ι x ≤ y)
    (hw : ∃ x : X, BL.Q3.WeakUnit (ι x)) (h : ∃ y : Y, y ∉ closure (range ι)) :
    Geometry ι :=
  ⟨hx,hy,hi,hn,ha,hI,hd,hw,h,inferInstance,inferInstance,
    has_modulus hx,has_modulus hy,extend_injective hi,(extend_le ι).trans hn,proper ι h,
    fun _ _ _ => map_modulus ι hi ha hI, fun _ _ _ hm hu => ideal_complex ι hI hm hu⟩

end Cx

namespace Phase

theorem geometry : Cx.Geometry inc := by
  let _ : HasSolidNorm X := Enlargement.solid
  have hw := Enlargement.weak_unit Base.inc base_zero Base.all_pos
  have hid := Enlargement.ideal Base.inc Base.ideal
  exact Cx.geometry inc (Enlargement.am (El.isAM _)) (El.isAM _)
    (Enlargement.inj _ Base.injective base_zero) norm_inc
    (Enlargement.modulus _ Base.inc_abs base_zero) hid
    (Enlargement.order_dense _ hid hw) hw (Enlargement.proper _ Base.proper)

theorem calderon : Cx.CalderonC inc :=
  Cx.of_real_orbits inc norm_inc
    (Enlargement.calderon _ Base.contractive base_zero Base.range_of_bound Base.calderon) orbit

theorem cost : Cx.CostC inc :=
  Cx.transfer_cost inc (Enlargement.lower _ Base.lower)

end Phase

/-- The complexified inclusion is contractive, with order dense ideal
on real parts and proper norm closure. It gives a complex Calderón
couple whose real test pairs of identical complex K-functionals force
endpoint norm at least m/100 for every complex-linear realization. -/
theorem complex : Cx.Geometry Phase.inc ∧ Cx.CalderonC Phase.inc ∧
    ¬ Cx.UniformC Phase.inc ∧ Cx.CostC Phase.inc :=
  ⟨Phase.geometry, Phase.calderon, Cx.not_uniform _ Phase.cost, Phase.cost⟩

end BL.CM
