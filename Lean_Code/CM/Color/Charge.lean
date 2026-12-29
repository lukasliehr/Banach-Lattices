import Mathlib

/-! # Finite charges and bounds on finite disjoint families -/
open Filter Topology Set
open scoped Classical
noncomputable section
namespace BL.CM.Color

structure Charge (Q : Type) where
  val : Set Q → ℝ
  empty : val ∅ = 0
  nonneg : ∀ A, 0 ≤ val A
  add : ∀ A B, Disjoint A B → val (A ∪ B) = val A + val B

variable {Q ι : Type}
instance : CoeFun (Charge Q) (fun _ => Set Q → ℝ) := ⟨Charge.val⟩

namespace Charge

def total (s : Finset ι) (f : ι → Charge Q) : Charge Q where
  val A := ∑ i ∈ s, f i A
  empty := by simp [empty]
  nonneg A := Finset.sum_nonneg fun i _ => (f i).nonneg A
  add A B h := by simp only [fun i => (f i).add _ _ h,Finset.sum_add_distrib]

variable (μ : Charge Q)

theorem mono {A B : Set Q} (h : A ⊆ B) : μ A ≤ μ B := by
  have he := μ.add (B \ A) A disjoint_sdiff_left
  rw [sdiff_union_of_subset h] at he
  exact le_add_of_nonneg_left (μ.nonneg _) |>.trans_eq he.symm

theorem union_le (A B : Set Q) : μ (A ∪ B) ≤ μ A + μ B := by
  have he := μ.add (A \ B) B disjoint_sdiff_left
  rw [sdiff_union_self] at he
  exact he.le.trans (add_le_add_left (μ.mono sdiff_subset) _)

theorem remove (A B : Set Q) : μ A - μ B ≤ μ (A \ B) := by
  rw [sub_le_iff_le_add]
  exact (μ.mono (show A ⊆ A \ B ∪ B by grind)).trans (μ.union_le ..)

theorem cover_le (s : Finset ι) (A : ι → Set Q) :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (μ.union_le ..).trans (add_le_add_right ih _)

theorem cover_eq (s : Finset ι) (A : ι → Set Q) (h : (s : Set ι).PairwiseDisjoint A) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i s hi ih =>
    have hd : Disjoint (A i) (⋃ j ∈ s, A j) :=
      disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
          (by rintro rfl; contradiction)
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert, μ.add _ _ hd,
      ih (fun a ha b hb => h (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb))]

theorem finite_many {c : ℝ} (hc : 0 < c) {S : Set ι}
    (h : ∀ s : Finset ι, ↑s ⊆ S → ∃ A : ι → Set Q,
      (s : Set ι).PairwiseDisjoint A ∧ ∀ i ∈ s, c ≤ μ (A i)) : S.Finite := by
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (μ univ / c)
  obtain ⟨s,hs,hh⟩ := Set.Infinite.exists_subset_card_eq hinf n
  obtain ⟨A, hd,hl⟩ := h s hs
  have hl' : (n : ℝ)*c ≤ μ univ := by
    rw [← hh,← nsmul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_le_sum hl).trans ((μ.cover_eq s A hd).symm.le.trans (μ.mono (subset_univ _)))
  exact (not_le_of_gt ((div_lt_iff₀ hc).mp hn)) hl'

end Charge

theorem budget {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 < δ i) ∧ ∀ s : Finset ℕ, ∑ i ∈ s, δ i ≤ c := by
  let δ := fun n : ℕ => (1/2 : ℝ)^n * (c/2)
  have he : HasSum δ c := by
    have he := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_right (c/2)
    rwa [show (1-(1/2:ℝ))⁻¹*(c/2) = c by ring] at he
  exact ⟨δ, fun n => by unfold δ; positivity, fun s =>
    (he.summable.sum_le_tsum s (fun n _ => by unfold δ; positivity)).trans_eq he.tsum_eq⟩

theorem budget_subseq {c : ℝ} {δ : ℕ → ℝ}
    (h : ∀ s : Finset ℕ, ∑ i ∈ s, δ i ≤ c) {v : ℕ → ℕ} (hv : StrictMono v) (s : Finset ℕ) :
    ∑ i ∈ s, δ (v i) ≤ c := by
  simpa only [Finset.sum_image hv.injective.injOn] using h (s.image v)

end BL.CM.Color
