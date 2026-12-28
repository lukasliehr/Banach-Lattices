import Lean_Code.Approximation.Codes.Labels
import Lean_Code.Approximation.Codes.Fibers

/-!
# The simultaneous binary construction

Each level carries separating forms, their word length and a family of
linear labels. The labels from any two different indices are jointly
surjective and no nonzero dual vector has low degree after pullback.
-/

namespace BL.A1
open Binary Finset
noncomputable section

/-- Select one full system. The first map in the final conjunction records
how binary words yield sums of the chosen forms. -/
theorem codes_exist (n : ℕ) :
    ∃ c : Codes n, Function.Surjective (transpose (forms c.b)) ∧
      ∀ k x, c.length x ≤ k ↔ x ∈ (ball (d n) k).image (transpose (forms c.b)) := by
  obtain ⟨b,hb,hsep,hT⟩ := separating_forms n
  let T := transpose (forms b)
  obtain ⟨B,hB⟩ := Binary.labels n T hT
  let opposite (t : Label n) : Label n := (t.1, !t.2)
  have different (t : Label n) : t ≠ opposite t := by
    rcases t with ⟨i, _ | _⟩ <;> simp [opposite]
  have hpair (t u : Label n) (htu : t ≠ u) :
      Function.Surjective fun x => (transpose (B t) x, transpose (B u) x) := by
    apply pair_onto
    intro x y he
    have hz : (x,y) = 0 := by
      by_contra hn
      have h := hB t u htu x y hn
      rw [he, degree_zero] at h
      exact Nat.not_lt_zero _ h
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  have hon (t : Label n) : Function.Surjective (transpose (B t)) := by
    intro y
    obtain ⟨x,hx⟩ := hpair t (opposite t) (different t) (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have hhigh (t : Label n) (η : H n) (hne : η ≠ 0) :
      2 * (d n / 128) < degree T hT (B t η) := by
    have hh := hB t (opposite t) (different t) η 0 (fun h => hne (congrArg Prod.fst h))
    rwa [map_zero, add_zero] at hh
  let c : Codes n := {
    b := b
    b_ne := hb
    separation := hsep
    length := degree T hT
    length_zero := degree_zero _ _
    length_add := degree_add _ _
    length_b := degree_form b hT
    π := fun t => transpose (B t)
    dual := B
    adjoint := fun t => transpose_dot (B t)
    onto := hon
    pair := hpair
    high := hhigh }
  exact ⟨c, hT, degree_small T hT⟩

/-- The selected data at every level, with the fixed initial exponent ten. -/
def codes (n : ℕ) : Codes n := (codes_exist n).choose

theorem codes_degree (n k : ℕ) (x : G n) :
    (codes n).length x ≤ k ↔
      x ∈ (ball (d n) k).image (transpose (forms (codes n).b)) :=
  (codes_exist n).choose_spec.2 k x

/-- The count of all short sums, including the zero form. -/
theorem codes_short (n : ℕ) :
    (univ.filter (fun x : G n => (codes n).length x ≤ d n / 16)).card <
      2 ^ (3 * d n / 8) := by
  obtain ⟨hdiv, hd⟩ := dimension n
  have he : 3 * d n / 8 = 3 * (d n / 16) + 3 * (d n / 16) := by omega
  rw [he]
  refine lt_of_le_of_lt ?_ (ball_small (d n) _ hdiv hd (by omega))
  apply le_trans _ (card_image_le (f := transpose (forms (codes n).b)))
  apply card_le_card
  intro x hx
  exact (codes_degree n _ x).mp (mem_filter.mp hx).2

/-- The separating forms linearly generate the entire dual group. -/
theorem codes_span (n : ℕ) :
    Submodule.span (ZMod 2) (Set.range (codes n).b) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨w, hw⟩ := (codes_exist n).choose_spec.1 x
  let T := transpose (forms (codes n).b)
  change T w = x at hw
  have he : ∑ i, w i • (Pi.single i 1 : Bits (d n)) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hw, ← he, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  rw [show T (Pi.single i 1) = (codes n).b i from transpose_forms_single _ _]
  exact Submodule.subset_span (Set.mem_range_self _)

end
end BL.A1
