import Lean_Code.Preduals.Coloring.Configurations

/-!
# A finite block coloring for A3

The construction uses ordinal walks as in S. Shelah, Strong negative
partition relations below the continuum (1991). The constant rectangle
argument here uses injections into the predecessor cardinal to define
the walks. A single separating bit suffices to amplify the result for
ordered pairs.
-/

open Cardinal Order
namespace BL.A3
open Walks

/-- At the successor of any regular cardinal above the first uncountable
cardinal, construct the required coloring with up to that many colors. -/
theorem coloringAt (C : Type) [Nonempty C] (l : Cardinal.{0})
    (hl : ℵ₁ < l) (hr : l.IsRegular) (hc : #C ≤ l) :
    ∃ c : (succ l).ord.ToType → (succ l).ord.ToType → C, StrongColoring c := by
  let L := l.ord.ToType
  let K := (succ l).ord.ToType
  let _ : Tall L := tall_ord hr (aleph0_lt_aleph_one.trans hl)
  let _ : Tall K := tall_ord (isRegular_succ hr.aleph0_le) (hr.aleph0_le.trans_lt (lt_succ _))
  have hs : #K = succ #L := by rw [show #L = l from mk_ord_toType l]; exact mk_ord_toType _
  have hL : ℵ₁ < #L := hl.trans_eq (mk_ord_toType _).symm
  have ha : #L < #K := (lt_succ _).trans_eq hs.symm
  have he : #K ≤ #(Set L) := by rw [hs,mk_set]; exact succ_le_of_lt (cantor _)
  obtain ⟨d⟩ := he
  have hj : #(L × C × C) ≤ #K := by
    have hC : #C ≤ #L := hc.trans_eq (mk_ord_toType _).symm
    rw [mk_prod,mk_prod,lift_id,lift_id,lift_id]
    have hLL := Cardinal.mul_eq_self (Tall.unc (K := L)).le
    exact (mul_le_mul' le_rfl ((mul_le_mul' hC hC).trans_eq hLL)).trans
      (hLL.le.trans ha.le)
  obtain ⟨f,hf⟩ := rectangles hs hL hj
  exact amplify d ha f hf

/-- A symmetric coloring on a type in universe zero, with the size bound
chosen independently of the size of the color type. -/
theorem coloring (C : Type) [Nonempty C] (bound : Cardinal.{0}) :
    ∃ (l : Cardinal.{0}) (K : Type) (c : K → K → C), bound < l ∧ ℵ₁ < l ∧
      l.IsRegular ∧ #K = succ l ∧ (#K).IsRegular ∧ StrongColoring c := by
  let m := max (max bound ℵ₁) #C
  have hm : ℵ₁ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hb : bound ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hr : (succ m).IsRegular := isRegular_succ (aleph0_lt_aleph_one.le.trans hm)
  have hl := hm.trans_lt (lt_succ m)
  have hc : #C ≤ succ m := (le_max_right _ _).trans (le_succ m)
  obtain ⟨c,h⟩ := coloringAt C _ hl hr hc
  refine ⟨succ m, (succ (succ m)).ord.ToType, c, hb.trans_lt (lt_succ _),
    hl, hr, mk_ord_toType _, ?_, h⟩
  rw [mk_ord_toType]
  exact isRegular_succ hr.aleph0_le

end BL.A3
