import Lean_Code.Approximation.Codes.Defs

/-!
# Counting binary words and avoiding small sets

All estimates use natural-number cardinalities. Surjective tests can be
handled simultaneously by one injection between finite products.
-/

namespace BL.A1.Binary
open Finset
noncomputable section

abbrev Bits (r : ℕ) := Fin r → ZMod 2

theorem bit_one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  revert a
  decide

theorem card_bits (r : ℕ) : Fintype.card (Bits r) = 2 ^ r := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Simultaneous avoidance of a finite bad set by surjective linear tests.
If every point fails at a test, retain that test and its bad value. Translating
the original point by a lift of an arbitrary target point gives an injection,
contrary to the strict cardinal bound. -/
theorem avoid {Ω Y I : Type} [AddCommGroup Ω] [Module (ZMod 2) Ω] [Finite Ω]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y] [Fintype I]
    (T : I → Ω →ₗ[ZMod 2] Y) (hT : ∀ i, Function.Surjective (T i))
    (bad : Finset Y) (h : Fintype.card I * bad.card < Fintype.card Y) :
    ∃ ω : Ω, ∀ i, T i ω ∉ bad := by
  classical
  let _ := Fintype.ofFinite Ω
  by_contra! hfail
  choose i hi using hfail
  choose r hr using hT
  let f : Ω × Y → (I × ↥bad) × Ω := fun ⟨x,y⟩ =>
    ((i x, ⟨T (i x) x, hi x⟩), x + r (i x) y)
  have hinj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have h₁ : i x = i u := congrArg (fun z => z.1.1) he
    have h₂ : T (i x) x = T (i u) u := congrArg (fun z => z.1.2.val) he
    have h₃ : x + r (i x) y = u + r (i u) v := congrArg Prod.snd he
    rw [h₁] at h₂ h₃
    have h₄ := congrArg (T (i u)) h₃
    rw [map_add, map_add, h₂, hr, hr] at h₄
    have hy : y = v := add_left_cancel h₄
    rw [hy] at h₃
    exact Prod.ext (add_right_cancel h₃) hy
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Nat.mul_comm (Fintype.card Ω)] at hc
  exact (Nat.mul_lt_mul_of_pos_right h (Fintype.card_pos (α := Ω))).not_ge hc

def supp {r : ℕ} (x : Bits r) : Finset (Fin r) := univ.filter (fun i => x i ≠ 0)

def weight {r : ℕ} (x : Bits r) : ℕ := (supp x).card

@[simp] theorem mem_supp {r : ℕ} (x : Bits r) (i : Fin r) :
    i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

theorem supp_injective (r : ℕ) : Function.Injective (@supp r) := by
  intro x y he
  ext i
  have h : x i ≠ 0 ↔ y i ≠ 0 := by rw [← mem_supp, ← mem_supp, he]
  by_cases hx : x i = 0
  · have hy : y i = 0 := by_contra fun h' => h.mpr h' hx
    rw [hx, hy]
  · rw [bit_one _ hx, bit_one _ (h.mp hx)]

@[simp] theorem weight_zero (r : ℕ) : weight (0 : Bits r) = 0 := by
  simp [weight, supp]

theorem weight_add {r : ℕ} (x y : Bits r) : weight (x+y) ≤ weight x + weight y := by
  apply le_trans _ (card_union_le (supp x) (supp y))
  apply card_le_card
  intro i hi
  rw [mem_union, mem_supp, mem_supp]
  rw [mem_supp, Pi.add_apply] at hi
  by_contra! h
  exact hi (by simp [h])

theorem weight_single {r : ℕ} (i : Fin r) : weight (Pi.single i 1) ≤ 1 := by
  have h : supp (Pi.single i 1) ⊆ {i} := by
    intro j hj
    rw [mem_supp] at hj
    by_contra hji
    exact hj (Pi.single_eq_of_ne (by simpa using hji) _)
  exact (card_le_card h).trans (card_singleton _).le

def ball (r k : ℕ) : Finset (Bits r) := univ.filter (fun x => weight x ≤ k)

@[simp] theorem mem_ball {r k : ℕ} {x : Bits r} : x ∈ ball r k ↔ weight x ≤ k := by
  simp [ball]

private theorem weighted_count (r k : ℕ) : (ball r k).card * 8 ^ (r-k) ≤ 9 ^ r := by
  let B := (ball r k).image supp
  have he : B.card = (ball r k).card := card_image_of_injective _ (supp_injective _)
  have hsum : ∑ s ∈ (univ : Finset (Fin r)).powerset, 8 ^ (r - s.card) = 9 ^ r := by
    have h := prod_add (fun _ : Fin r => (1:ℕ)) (fun _ => 8) univ
    simpa [prod_const, card_sdiff] using h.symm
  rw [← he, ← hsum]
  calc
    _ = ∑ _s ∈ B, 8 ^ (r-k) := by simp
    _ ≤ ∑ s ∈ B, 8 ^ (r - s.card) := by
      refine sum_le_sum ?_
      intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      exact Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_left (mem_ball.mp hx) _)
    _ ≤ _ := sum_le_sum_of_subset fun _ _ => mem_powerset.mpr (subset_univ _)

/-- The weighted binomial estimate in blocks of sixteen coordinates. -/
theorem ball_small (r k : ℕ) (hdiv : 16 * (r / 16) = r) (hr : 0 < r) (hk : k ≤ r) :
    (ball r k).card < 2 ^ (3 * (r / 16) + 3 * k) := by
  apply Nat.lt_of_mul_lt_mul_right (a := 8 ^ (r-k))
  refine (weighted_count r k).trans_lt ?_
  have hpow : 9 ^ r < 2 ^ (51 * (r / 16)) := by
    calc
      _ = (9 ^ 16) ^ (r / 16) := by rw [← Nat.pow_mul, hdiv]
      _ < (2 ^ 51) ^ (r / 16) := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = _ := (Nat.pow_mul ..).symm
  refine hpow.trans_eq ?_
  rw [show 8 = 2^3 by norm_num, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

end
end BL.A1.Binary
