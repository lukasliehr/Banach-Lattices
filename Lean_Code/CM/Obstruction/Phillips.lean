import Lean_Code.CM.Obstruction.Sparse
/-! Quantitative Phillips estimate for evaluations on bounded functions. -/
open Filter Topology Set Classical
noncomputable section
namespace BL.CM
namespace Sparse

theorem at_most_one {I : Type} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) :
    |∑ i ∈ s, f i| ≤ 1 := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i,hi,hi'⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hne => hu i hi j hj hne.symm hi')]
    exact hf _
  · push Not at h
    rw [Finset.sum_eq_zero h]
    simp

theorem signed_single (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ i, |c i| ≤ 1) (n : ℕ) :
    |∑ i ∈ s, c i * (if n = i then 1 else 0)| ≤ 1 := by
  simp_rw [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  split
  · apply hc
  · simp

theorem scalar_trim (N n : ℕ) (A : Set ℕ) :
    flag A n - (∑ i ∈ initial A N, (if n = i then (1:ℝ) else 0)) =
    if n < N then 0 else flag A n := by
  rw [Finset.sum_ite_eq]
  by_cases hn : n < N <;> by_cases ha : n ∈ A <;> simp [initial,flag,hn,ha]

theorem signed_trim (A : Branch → Set ℕ) (s : Finset Branch) (N : ℕ)
    (hs : ∀ n ≥ N, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n ∈ A i → n ∉ A j)
    (c : Branch → ℝ) (hc : ∀ i, |c i| ≤ 1) (n : ℕ) :
    |∑ i ∈ s, c i * (flag (A i) n -
       ∑ j ∈ initial (A i) N, (if n = j then (1:ℝ) else 0))| ≤ 1 := by
  simp_rw [scalar_trim]
  by_cases hn : n < N
  · simp [hn]
  simp only [if_neg hn]
  apply at_most_one
  · intro i
    exact (abs_mul ..).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (flag_le _ _))
  · intro i hi j hj hne he
    have hni : n ∈ A i := by
      by_contra hni
      simp [flag,hni] at he
    simp [flag,hs n (le_of_not_gt hn) i hi j hj hne hni]

end Sparse

namespace Bin
open El Sparse

abbrev X := B ℕ

def χ (A : Set ℕ) : X := El.make _ (flag A) trivial ⟨1,zero_le_one,flag_le A⟩
def e (i : ℕ) : X := χ {i}
@[simp] theorem eval_χ (A : Set ℕ) (n) : val (χ A) n = flag A n := rfl
@[simp] theorem eval_e (i n : ℕ) : val (e i) n = if n = i then 1 else 0 := by
  simp [e,flag]
theorem χ_bound (A) : ‖χ A‖ ≤ 1 := El.bound _ zero_le_one (flag_le A)

theorem sparse : UnitSums e := by
  intro s c hc
  apply El.bound _ zero_le_one
  intro n
  simp only [El.sum, El.smul,eval_e]
  exact signed_single _ _ hc n

theorem tests : Tests χ e := by
  intro A _ s N hs c hc
  apply El.bound _ (by norm_num)
  intro n
  simp only [El.sum, El.smul, Trim,El.sub,eval_e,eval_χ]
  exact (signed_trim _ _ _ hs _ hc _).trans (by norm_num)

theorem phillips (φ : ℕ → X →L[ℝ] ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 4*δ < d)
    (hsmall : ∀ b : X, ‖b‖ ≤ 1 → ∀ᶠ n in atTop, |φ n b| ≤ δ)
    (hdiag : ∀ n, d ≤ |φ n (e n)|) : False := by
  have hn (s : Finset ℕ) : ‖∑ j ∈ s, e j‖ ≤ 1 := by
    simpa using sparse s (fun _ => 1) (by simp)
  obtain ⟨A,_,hA,h⟩ := Sparse.select sparse tests φ Set.infinite_univ hδ
    (Filter.Eventually.of_forall hdiag) (fun s => hsmall _ (hn s))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsmall _ (χ_bound A))
  obtain ⟨i,hi,hNi⟩ := hA.exists_gt N
  linarith [h i hi,hN i hNi.le]

end Bin
end BL.CM
