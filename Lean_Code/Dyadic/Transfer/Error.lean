import Lean_Code.Dyadic.Transfer.Basic

/-! # Comparing linear combinations with finite disjoint coordinate restrictions -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8.Transfer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (P : Profile X) (x : ℕ → X) (F : ℕ → Finset Cell)

def main (s : Finset ℕ) (a : ℕ → ℝ) (c : Cell) :=
  ∑ i ∈ s, if c ∈ F i then |a i| * P.b (x i) c else 0

def noise (s : Finset ℕ) (a : ℕ → ℝ) : Cell → ℝ :=
  ∑ i ∈ s, |a i| • removed (F i) (P.b (x i))

def retained (i : ℕ) := W (F i) (P.b (x i))

theorem main_at {s : Finset ℕ} (a : ℕ → ℝ) (hd : (s : Set ℕ).PairwiseDisjoint F)
    {i : ℕ} (hi : i ∈ s) {c : Cell} (hc : c ∈ F i) :
    main P x F s a c = |a i| * P.b (x i) c := by
  rw [main,sum_eq_single_of_mem i hi,if_pos hc]
  exact fun j hj hji => if_neg (disjoint_left.mp (hd hi hj hji.symm) hc)

theorem main_off {s : Finset ℕ} (a : ℕ → ℝ) {c : Cell} (hc : c ∉ s.biUnion F) :
    main P x F s a c = 0 :=
  sum_eq_zero fun i hi => if_neg fun h => hc (mem_biUnion.mpr ⟨i,hi,h⟩)

theorem difference (s : Finset ℕ) (a : ℕ → ℝ) (hd : (s : Set ℕ).PairwiseDisjoint F)
    (c : Cell) :
    |P.b (∑ i ∈ s, a i • x i) c - main P x F s a c| ≤ noise P x F s a c := by
  by_cases hc : c ∈ s.biUnion F
  · obtain ⟨i,hi,hci⟩ := mem_biUnion.mp hc
    rw [main_at P x F a hd hi hci,← P.smul]
    refine (P.abs_sub _ _ _).trans ?_
    have he : (∑ i ∈ s, a i • x i) - a i • x i = ∑ j ∈ s.erase i, a j • x j :=
      sub_eq_iff_eq_add.mpr (sum_erase_add _ _ hi).symm
    rw [he]
    refine (P.bound_sum _ _ _).trans_eq ?_
    rw [noise, Finset.sum_apply, ← sum_erase_add s _ hi]
    simp only [Pi.smul_apply, smul_eq_mul, removed, if_pos hci, mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [P.smul,if_neg (disjoint_left.mp (hd hi hj hne.symm) hci)]
  · rw [main_off P x F a hc,sub_zero,abs_of_nonneg (P.nonneg _ _)]
    refine (P.bound_sum _ _ _).trans_eq ?_
    rw [noise, Finset.sum_apply]
    refine sum_congr rfl fun i hi => ?_
    rw [P.smul,Pi.smul_apply,smul_eq_mul,removed,if_neg (fun h => hc
      (mem_biUnion.mpr ⟨i,hi,h⟩))]

theorem test_noise (s : Finset ℕ) (a ε : ℕ → ℝ) (t : Finset Cell)
    (ho : ∀ i, Omitted P (x i) (F i) (ε i)) :
    test t (noise P x F s a) ≤ ∑ i ∈ s, |a i| * ε i := by
  refine (test_sum ..).trans (sum_le_sum fun i _ => ?_)
  rw [test_smul,abs_abs]
  exact mul_le_mul_of_nonneg_left ((ho i).removed_le t) (abs_nonneg _)

theorem main_square (s : Finset ℕ) (a : ℕ → ℝ) (hd : (s : Set ℕ).PairwiseDisjoint F) :
    test (s.biUnion F) (main P x F s a) ^ 2 =
      gauge (∑ i ∈ s, a i ^ 2 • retained P x F i) := by
  rw [test_sq, W, sum_biUnion hd]
  refine congrArg gauge (sum_congr rfl fun i hi => ?_)
  rw [retained,W,smul_sum]
  exact sum_congr rfl fun c hc => by
    rw [main_at P x F a hd hi hc,mul_pow,sq_abs,mul_smul]

theorem main_max (s : Finset ℕ) (a : ℕ → ℝ) (t : Finset Cell) :
    test t (main P x F s a) ≤ test (s.biUnion F) (main P x F s a) := by
  have he : W t (main P x F s a) =
      W (t.filter (fun c => c ∈ s.biUnion F)) (main P x F s a) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc h
    rw [main_off P x F a (fun h' => h (mem_filter.mpr ⟨hc,h'⟩))]
    simp
  refine le_trans (b := test (t.filter (fun c => c ∈ s.biUnion F)) (main P x F s a))
    (le_of_eq (congrArg (fun z => Real.sqrt (gauge z)) he)) ?_
  exact test_subset (fun c hc => (mem_filter.mp hc).2) _

/-- Only the triangle inequality for the coordinates is used. No
disjointness of functions in the source space is needed. -/
theorem error (s : Finset ℕ) (a ε : ℕ → ℝ) (hd : (s : Set ℕ).PairwiseDisjoint F)
    (ho : ∀ i, Omitted P (x i) (F i) (ε i)) :
    |‖∑ i ∈ s, a i • x i‖ - test (s.biUnion F) (main P x F s a)| ≤
      ∑ i ∈ s, |a i| * ε i := by
  let z := ∑ i ∈ s, a i • x i
  have he (t : Finset Cell) :
      |test t (P.b z) - test t (main P x F s a)| ≤ ∑ i ∈ s, |a i| * ε i := by
    refine (test_lip ..).trans ((test_mono Subset.rfl ?_).trans
      (test_noise P x F s a ε t ho))
    exact fun c _ => (difference P x F s a hd c).trans (le_abs_self _)
  apply abs_le.mpr
  constructor
  · have h := (abs_le.mp (he (s.biUnion F))).1
    change _ ≤ ‖z‖ - _
    linarith [P.test_le z (s.biUnion F)]
  · apply sub_le_iff_le_add.mpr
    apply P.norm_le
    intro t
    change test t (P.b z) ≤ _
    linarith [(abs_le.mp (he t)).2, main_max P x F s a t]

end BL.Q8.Transfer
end
