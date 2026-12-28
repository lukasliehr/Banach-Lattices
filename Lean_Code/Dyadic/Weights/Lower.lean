import Lean_Code.Dyadic.Weights.Build

/-! # The uniform lower bound within each group of consecutive levels -/

open Finset Classical
noncomputable section
namespace BL.Q8

/-- Reindex the lower estimate of a finite family along any injection of
a finite subset into its index range. -/
theorem Family.lower_image {u b : ℕ → Vec} {n r : ℕ} (h : Family u n r b)
    {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hin : ∀ i ∈ s, f i < r)
    (hinj : Set.InjOn f (s : Set ι)) (a : ι → ℝ) :
    (∑ i ∈ s, |a i|) ≤ 2 * gauge (∑ i ∈ s, a i • b (f i)) := by
  let c (k : ℕ) := if hp : ∃ i ∈ s, f i = k then a hp.choose else 0
  have hc (i : ι) (hi : i ∈ s) : c (f i) = a i := by
    have he : ∃ j ∈ s, f j = f i := ⟨i,hi,rfl⟩
    rw [show c (f i) = _ from dif_pos he]
    exact congrArg a (hinj he.choose_spec.1 hi he.choose_spec.2)
  have hz (k : ℕ) (hk : k ∉ s.image f) : c k = 0 := dif_neg (mt mem_image.mpr hk)
  have hsub : s.image f ⊆ range r := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hin _ hi)
  have hs : ∑ i ∈ s, |a i| = ∑ k ∈ range r, |c k| := by
    rw [← sum_subset hsub (fun k _ hk => by rw [hz k hk,abs_zero]),sum_image hinj]
    exact sum_congr rfl fun i hi => by rw [hc _ hi]
  have hb : ∑ i ∈ s, a i • b (f i) = ∑ k ∈ range r, c k • b k := by
    rw [← sum_subset hsub (fun k _ hk => by rw [hz k hk,zero_smul]),sum_image hinj]
    exact sum_congr rfl fun i hi => by rw [hc _ hi]
  rw [hs,hb]
  exact h.lower c

open BL.Q8.Build

theorem weight_lower_group (s : Finset Cell) (j : ℕ)
    (h : ∀ c ∈ s, group c.1 = j) (a : Cell → ℝ) :
    (∑ c ∈ s, |a c|) ≤ 2 * gauge (∑ c ∈ s, a c • weight c) := by
  let f (z : Cell × ℕ) := slot z.1 z.2
  let t := s ×ˢ range (count j)
  have hu (z : Cell × ℕ) (hz : z ∈ t) : group z.1.1 = j ∧ z.2 < count (group z.1.1) := by
    obtain ⟨hc,hi⟩ := mem_product.mp hz
    exact ⟨h _ hc,by rw [h _ hc]; exact mem_range.mp hi⟩
  have hin (z : Cell × ℕ) (hz : z ∈ t) : f z < width j := by
    obtain ⟨he,hi⟩ := hu z hz
    exact (slot_mem hi).trans_eq (congrArg width he)
  have hinj : Set.InjOn f (t : Set (Cell × ℕ)) := by
    rintro ⟨c,i⟩ hi ⟨d,l⟩ hl heq
    have he := (hu _ hi).1.trans (hu _ hl).1.symm
    change slot c i = slot d l at heq
    rcases lt_trichotomy (key c) (key d) with hlt | hk | hgt
    · exact ((slot_lt he hlt (hu _ hi).2 l).ne heq).elim
    · have hcd := key_injective hk
      subst d
      have hil : i = l := Nat.add_left_cancel heq
      rw [hil]
    · exact ((slot_lt he.symm hgt (hu _ hl).2 i).ne heq.symm).elim
  have hj : 0 < (count j : ℝ) := by exact_mod_cast count_pos j
  let b (z : Cell × ℕ) := (count j : ℝ)⁻¹ * a z.1
  have hsum : ∑ z ∈ t, |b z| = ∑ c ∈ s, |a c| := by
    rw [sum_product]
    refine sum_congr rfl fun c _ => ?_
    change ∑ _ ∈ range (count j), |(count j : ℝ)⁻¹ * a c| = |a c|
    rw [sum_const,nsmul_eq_mul,card_range,abs_mul,abs_of_pos (inv_pos.mpr hj),
      ← mul_assoc,mul_inv_cancel₀ hj.ne',one_mul]
  have hvec : ∑ z ∈ t, b z • atom j (f z) = ∑ c ∈ s, a c • weight c := by
    rw [sum_product]
    refine sum_congr rfl fun c hc => ?_
    unfold weight mean pieces
    rw [h _ hc,smul_sum,smul_sum]
    exact sum_congr rfl fun i _ => by
      change ((count j : ℝ)⁻¹ * a c) • atom j (slot c i) = _
      rw [mul_smul, smul_comm]
  have H := (atom_family j).lower_image t f hin hinj b
  rwa [hsum,hvec] at H

theorem weight_lower (c : Cell) : 1/2 ≤ gauge (weight c) := by
  have h := weight_lower_group {c} (group c.1) (by simp) (fun _ => 1)
  simp only [sum_singleton,abs_one,one_smul] at h
  linarith

end BL.Q8
end
