import Lean_Code.Approximation.Codes.Linear

/-! # Separating forms and the least weight of a representing binary word -/

namespace BL.A1.Binary
open Finset
noncomputable section

theorem dimension (n : ℕ) : 16 * (d n / 16) = d n ∧ 0 < d n := by
  have he : d n = 16 * 2 ^ (6+n) := by
    rw [d, show 10+n = 4+(6+n) by omega, pow_add]
    norm_num
  rw [he]
  have h : 0 < (2 : ℕ) ^ (6+n) := by positivity
  omega

theorem dimension_large (n : ℕ) : 12 + n ≤ d n / 16 := by
  have he : d n = 16 * 2 ^ (6+n) := by
    rw [d, show 10+n = 4+(6+n) by omega, pow_add]
    norm_num
  rw [he]
  have h : 12 + n ≤ 2 ^ (6+n) := by
    clear he
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [← Nat.add_assoc 6 n 1, pow_succ]
      omega
  omega

private theorem form_choices (r : ℕ) (hdiv : 16 * (r / 16) = r) (hr : 0 < r) :
    Fintype.card {x : Bits (r / 2) // x ≠ 0} * (ball r (r/16)).card <
      Fintype.card (Bits r) := by
  have hc : Fintype.card {x : Bits (r / 2) // x ≠ 0} ≤ 2 ^ (r / 2) :=
    (Fintype.card_subtype_le _).trans (card_bits _).le
  rw [card_bits]
  calc
    _ ≤ 2 ^ (r/2) * (ball r (r/16)).card := Nat.mul_le_mul_right _ hc
    _ < 2 ^ (r/2) * 2 ^ (3 * (r / 16) + 3 * (r / 16)) :=
      Nat.mul_lt_mul_of_pos_left (ball_small r _ hdiv hr (by omega)) (by positivity)
    _ ≤ 2 ^ r := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Choose all forms at once by avoiding low weight evaluations at each
nonzero vector. Replacing zero rows preserves every observed separation. -/
theorem separating_forms (n : ℕ) :
    ∃ b : Fin (d n) → G n, (∀ i, b i ≠ 0) ∧
      (∀ x y : G n, x ≠ y →
        d n / 16 ≤ (univ.filter (fun i => b i ⬝ᵥ x ≠ b i ⬝ᵥ y)).card) ∧
      Function.Surjective (transpose (forms b)) := by
  obtain ⟨hdiv,hr⟩ := dimension n
  let T (x : {x : Bits (d n / 2) // x ≠ 0}) := testForms (d n) x.val
  obtain ⟨b₀,hb₀⟩ := avoid T (fun x => testForms_onto _ x.property)
    (ball (d n) (d n / 16)) (form_choices _ hdiv hr)
  let i₀ : Fin (d n / 2) := ⟨0, by omega⟩
  let v : G n := Pi.single i₀ 1
  have hv : v ≠ 0 := by
    intro he
    have := congrFun he i₀
    simp [v] at this
  let b (i : Fin (d n)) := if b₀ i = 0 then v else b₀ i
  have hne (i : Fin (d n)) : b i ≠ 0 := by
    unfold b
    split
    · exact hv
    · assumption
  have hlarge (x : G n) (hx : x ≠ 0) : d n / 16 < weight (forms b x) := by
    have hl : d n / 16 < weight (forms b₀ x) :=
      lt_of_not_ge (fun h => hb₀ ⟨x,hx⟩ (mem_ball.mpr h))
    refine hl.trans_le (card_le_card ?_)
    intro i hi
    rw [mem_supp] at hi ⊢
    change b₀ i ⬝ᵥ x ≠ 0 at hi
    have hb : b₀ i ≠ 0 := fun h => hi (h ▸ zero_dotProduct x)
    change b i ⬝ᵥ x ≠ 0
    simpa [b,hb] using hi
  refine ⟨b, hne, ?_, transpose_onto (forms b) ?_⟩
  · intro x y hxy
    refine (hlarge (x-y) (sub_ne_zero.mpr hxy)).le.trans (card_le_card ?_)
    intro i hi
    rw [mem_supp] at hi
    change b i ⬝ᵥ (x-y) ≠ 0 at hi
    rw [dotProduct_sub, sub_ne_zero] at hi
    exact mem_filter.mpr ⟨mem_univ _,hi⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hne
    have h := hlarge x hne
    rw [hx, weight_zero] at h
    omega

variable {m r : ℕ}

private theorem has_weight (T : Bits r →ₗ[ZMod 2] Bits m)
    (hT : Function.Surjective T) (x : Bits m) :
    ∃ k : ℕ, ∃ y, T y = x ∧ weight y = k := by
  obtain ⟨y,hy⟩ := hT x
  exact ⟨weight y, y, hy, rfl⟩

open Classical in
def degree (T : Bits r →ₗ[ZMod 2] Bits m) (hT : Function.Surjective T) (x : Bits m) :=
  Nat.find (has_weight T hT x)

theorem degree_spec (T : Bits r →ₗ[ZMod 2] Bits m)
    (hT : Function.Surjective T) (x : Bits m) :
    ∃ y, T y = x ∧ weight y = degree T hT x := by
  classical
  exact Nat.find_spec (has_weight T hT x)

theorem degree_min (T : Bits r →ₗ[ZMod 2] Bits m)
    (hT : Function.Surjective T) (y : Bits r) : degree T hT (T y) ≤ weight y := by
  classical
  exact Nat.find_min' (has_weight T hT (T y)) ⟨y, rfl, rfl⟩

theorem degree_zero (T : Bits r →ₗ[ZMod 2] Bits m) (hT : Function.Surjective T) :
    degree T hT 0 = 0 := by
  have h := degree_min T hT 0
  simpa using h

theorem degree_add (T : Bits r →ₗ[ZMod 2] Bits m) (hT : Function.Surjective T)
    (x y : Bits m) : degree T hT (x+y) ≤ degree T hT x + degree T hT y := by
  obtain ⟨u,hu,hu'⟩ := degree_spec T hT x
  obtain ⟨v,hv,hv'⟩ := degree_spec T hT y
  have h := (degree_min T hT (u+v)).trans (weight_add u v)
  rwa [map_add, hu, hv, hu', hv'] at h

theorem degree_form (b : Fin r → Bits m) (hb : Function.Surjective (transpose (forms b)))
    (i : Fin r) : degree _ hb (b i) ≤ 1 := by
  have h := (degree_min _ hb (Pi.single i 1)).trans (weight_single i)
  rwa [transpose_forms_single] at h

/-- A low degree vector is the image of a low weight binary word. -/
theorem degree_small (T : Bits r →ₗ[ZMod 2] Bits m) (hT : Function.Surjective T)
    (k : ℕ) (x : Bits m) : degree T hT x ≤ k ↔ x ∈ (ball r k).image T := by
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := degree_spec T hT x
    exact mem_image.mpr ⟨y, mem_ball.mpr (hy'.trans_le h),hy⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (degree_min T hT y).trans (mem_ball.mp hy)

end
end BL.A1.Binary
