import Lean_Code.Approximation.Codes.Defs

/-! # Equal sizes of the fibers of the label maps -/

namespace BL.A1.Codes
open Finset
noncomputable section

/-- Translation by a section of a surjective linear map gives a bijection
from the product of any fiber and the target to the domain. -/
theorem cardFiber {X Y : Type} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y] [DecidableEq Y]
    (T : X →ₗ[ZMod 2] Y) (h : Function.Surjective T) (y : Y) :
    (univ.filter (fun x => T x = y)).card * Fintype.card Y = Fintype.card X := by
  choose r hr using h
  let S := univ.filter (fun x => T x = y)
  let e : ↥S × Y ≃ X := {
    toFun p := p.1.val + r p.2 - r y
    invFun x := (⟨x - r (T x) + r y, mem_filter.mpr
      ⟨mem_univ _, by rw [map_add, map_sub, hr, hr, sub_self, zero_add]⟩⟩, T x)
    left_inv := by
      rintro ⟨⟨x,hx⟩,v⟩
      have h₀ : T x = y := (mem_filter.mp hx).2
      have h₁ : T (x + r v - r y) = v := by rw [map_sub,map_add,hr,hr,h₀]; abel
      exact Prod.ext (Subtype.ext (show x + r v - r y - r (T (x + r v - r y)) + r y = x
        by rw [h₁]; abel)) h₁
    right_inv := fun x => by
      change x - r (T x) + r y + r (T x) - r y = x
      abel }
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr e

variable {n : ℕ} (C : Codes n)

/-- Uniformity for normalized counting measure. -/
theorem uniform (t : Label n) (u : H n) :
    (univ.filter (fun x => C.π t x = u)).card * Fintype.card (H n) = Fintype.card (G n) :=
  cardFiber _ (C.onto t) u

/-- Pairwise independence for normalized counting measure. -/
theorem uniform_pair (t s : Label n) (hts : t ≠ s) (u v : H n) :
    (univ.filter (fun x => C.π t x = u ∧ C.π s x = v)).card *
      Fintype.card (H n) ^ 2 = Fintype.card (G n) := by
  have h := cardFiber ((C.π t).prod (C.π s)) (C.pair t s hts) (u,v)
  simpa [LinearMap.prod_apply, Function.prod, Fintype.card_prod, sq] using h

end
end BL.A1.Codes
