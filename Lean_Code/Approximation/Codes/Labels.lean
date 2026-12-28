import Lean_Code.Approximation.Codes.Forms

/-!
# Choosing all the label maps at once

For any two distinct labels, require every nonzero dual vector of their
joint map to avoid the low-degree set. This stronger condition gives the
individual estimates and joint surjectivity in a single counting argument.
-/

namespace BL.A1.Binary
open Finset
noncomputable section

private abbrev Index (n : ℕ) :=
  {p : Label n × Label n // p.1 ≠ p.2} × {v : H n × H n // v ≠ 0}

private abbrev Plans (n : ℕ) := Label n → H n →ₗ[ZMod 2] G n

private def pairTest (n : ℕ) (i : Index n) : Plans n →ₗ[ZMod 2] G n where
  toFun A := A i.1.val.1 i.2.val.1 + A i.1.val.2 i.2.val.2
  map_add' A B := by simp only [Pi.add_apply, LinearMap.add_apply]; abel
  map_smul' c A := by simp [smul_add]

private theorem pairTest_onto (n : ℕ) (i : Index n) : Function.Surjective (pairTest n i) := by
  obtain ⟨⟨⟨t,u⟩, htu⟩, ⟨⟨x,y⟩, hxy⟩⟩ := i
  change t ≠ u at htu
  change (x,y) ≠ 0 at hxy
  intro z
  let L (a : Fin (d n / 16)) : H n →ₗ[ZMod 2] G n :=
    (LinearMap.proj a : H n →ₗ[ZMod 2] ZMod 2).smulRight z
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro he
      exact hxy (Prod.ext hx he)
    obtain ⟨a,ha⟩ := point_exists hy
    refine ⟨Pi.single u (L a), ?_⟩
    change (Pi.single u (L a) : Plans n) t x + (Pi.single u (L a) : Plans n) u y = z
    rw [Pi.single_eq_of_ne htu, Pi.single_eq_same, LinearMap.zero_apply, zero_add]
    change y a • z = z
    rw [ha, one_smul]
  · obtain ⟨a,ha⟩ := point_exists hx
    refine ⟨Pi.single t (L a), ?_⟩
    change (Pi.single t (L a) : Plans n) t x + (Pi.single t (L a) : Plans n) u y = z
    rw [Pi.single_eq_of_ne htu.symm, Pi.single_eq_same, LinearMap.zero_apply, add_zero]
    change x a • z = z
    rw [ha, one_smul]

private theorem card_label_le (n : ℕ) : Fintype.card (Label n) ≤ 2 ^ (d n / 16) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, d_succ]
  calc
    _ = 2 ^ (12+n) := by
      rw [d, show 12+n = 2 + (10+n) by omega, pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (dimension_large n)

private theorem card_index_le (n : ℕ) : Fintype.card (Index n) ≤ 2 ^ (4 * (d n / 16)) := by
  have hc : Fintype.card (Label n × Label n) ≤ 2 ^ (d n / 16) * 2 ^ (d n / 16) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (card_label_le n) (card_label_le n)
  have he : Fintype.card (H n × H n) = 2 ^ (d n / 16) * 2 ^ (d n / 16) := by
    rw [Fintype.card_prod, card_bits]
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hc)
    ((Fintype.card_subtype_le _).trans he.le)).trans ?_
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem count_labels (n : ℕ) (T : Bits (d n) →ₗ[ZMod 2] G n) :
    Fintype.card (Index n) * ((ball (d n) (2 * (d n / 128))).image T).card <
      Fintype.card (G n) := by
  obtain ⟨hdiv,hr⟩ := dimension n
  let k := 2 * (d n / 128)
  have hshort := ball_small (d n) k hdiv hr (by unfold k; omega)
  rw [card_bits]
  refine (Nat.mul_le_mul (card_index_le n) card_image_le).trans_lt ?_
  refine (Nat.mul_lt_mul_of_pos_left hshort (by positivity)).trans_le ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)

theorem labels (n : ℕ) (T : Bits (d n) →ₗ[ZMod 2] G n) (hT : Function.Surjective T) :
    ∃ B : Plans n, ∀ t u, t ≠ u → ∀ x y, (x,y) ≠ 0 →
      2 * (d n / 128) < degree T hT (B t x + B u y) := by
  let _ : Finite (H n →ₗ[ZMod 2] G n) :=
    Finite.of_injective (fun A : H n →ₗ[ZMod 2] G n => (A : H n → G n))
      (fun _ _ h => LinearMap.ext (congrFun h))
  obtain ⟨B,hB⟩ := avoid (pairTest n) (pairTest_onto n) _ (count_labels n T)
  refine ⟨B, ?_⟩
  intro t u htu x y hxy
  apply lt_of_not_ge
  intro hlow
  exact hB (⟨(t,u),htu⟩, ⟨(x,y),hxy⟩) ((degree_small T hT _ _).mp hlow)

end
end BL.A1.Binary
