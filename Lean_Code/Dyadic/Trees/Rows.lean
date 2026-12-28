import Lean_Code.Dyadic.Trees.Vectors
import Lean_Code.Dyadic.Trees.Scales

/-! # Finite positive functionals and norming trees -/

open Finset Classical
noncomputable section

namespace BL.Q8

/-- Pair finite coordinates. Linearity in the first entry follows by symmetry. -/
def act (f : Vec) : Vec →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun i => f i)

theorem act_eq (f x : Vec) : act f x = ∑ i ∈ x.support, x i * f i := rfl

theorem act_on (f x : Vec) {s : Finset ℕ} (h : x.support ⊆ s) :
    act f x = ∑ i ∈ s, x i * f i :=
  x.sum_of_support_subset h (fun i a => a * f i) (fun _ _ => zero_mul _)

theorem act_comm (f x : Vec) : act f x = act x f := by
  rw [act_on f x (subset_union_left (s₂ := f.support)),
    act_on x f (subset_union_right (s₁ := x.support))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem act_unit (x : Vec) (i : ℕ) : act (unit i) x = x i := by
  rw [act_comm]
  exact (Finsupp.linearCombination_single ℝ (v := fun j => x j) 1 i).trans (one_mul _)

theorem act_nonneg {f x : Vec} (hf : 0 ≤ f) (hx : 0 ≤ x) : 0 ≤ act f x := by
  rw [act_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hx i) (hf i)

theorem act_mono {f x y : Vec} (hf : 0 ≤ f) (h : x ≤ y) : act f x ≤ act f y := by
  exact sub_nonneg.mp (by rw [← map_sub]; exact act_nonneg hf (sub_nonneg.mpr h))

theorem act_mono_left {f g x : Vec} (hx : 0 ≤ x) (h : f ≤ g) : act f x ≤ act g x := by
  rw [act_comm f, act_comm g]
  exact act_mono hx h

theorem act_disjoint {f x : Vec} (h : Disjoint f.support x.support) : act f x = 0 := by
  rw [act_eq]
  exact sum_eq_zero fun i hi => by rw [Finsupp.notMem_support_iff.mp
    (Finset.disjoint_left.mp h.symm hi), mul_zero]

theorem act_filter (f x : Vec) : act (f.filter (· ∈ x.support)) x = act f x := by
  rw [act_eq, act_eq]
  exact sum_congr rfl (fun i hi => by rw [Finsupp.filter_apply_pos _ _ hi])

namespace Tree

def past (s : Finset ℕ) (g : ℕ → Vec) (i : ℕ) : Finset ℕ :=
  (s.filter (· < i)).biUnion fun j => (g j).support

def Coded (J : ℕ) (s : Finset ℕ) (g : ℕ → Vec) (r : ℕ → ℕ) : Prop :=
  ∀ i ∈ s, r i = code J i (past s g i)

/-- Positive rows. Zero is a permitted child. Arbitrary coordinatewise
reductions at the root do not change the recorded child supports. -/
inductive Row : ℕ → Vec → Prop
  | leaf {f : Vec} (i : ℕ) (hn : 0 ≤ f) (h : f ≤ unit i) : Row 0 f
  | node {t : ℕ} (ht : 0 < t) (s : Finset ℕ) (g : ℕ → Vec) (r : ℕ → ℕ)
      (hc : s.card ≤ cap t) (hs : Successive s g) (hr : ∀ i ∈ s, Row (r i) (g i))
      (rule : Even t ∨ Coded t s g r) {f : Vec} (hn : 0 ≤ f)
      (h : f ≤ (W t)⁻¹ • ∑ i ∈ s, g i) : Row t f

theorem Row.nonneg {t f} (h : Row t f) : 0 ≤ f := by cases h <;> assumption

theorem Row.smaller {t f y} (h : Row t f) (hy : 0 ≤ y) (hle : y ≤ f) : Row t y := by
  cases h with
  | leaf i _ h => exact .leaf i hy (hle.trans h)
  | node ht s g r hc hs hr rule _ h => exact .node ht s g r hc hs hr rule hy (hle.trans h)

theorem Row.mask {t f} (h : Row t f) (s : Finset ℕ) : Row t (f.filter (· ∈ s)) := by
  apply h.smaller
  · intro i
    rw [Finsupp.filter_apply]
    split
    · exact h.nonneg i
    · exact le_rfl
  · intro i
    rw [Finsupp.filter_apply]
    split
    · exact le_rfl
    · exact h.nonneg i

theorem Row.zero : Row 0 0 := .leaf 0 le_rfl (unit_nonneg _)

theorem Row.bound {t f} (h : Row t f) (k : ℕ) : f k ≤ 1 ∧ (0 < t → f k ≤ (W t)⁻¹) := by
  induction h with
  | leaf i _ h =>
    refine ⟨le_trans (h k) ?_, by omega⟩
    by_cases hki : k = i <;> simp [unit,hki]
  | @node t ht s g r hc hs hr rule f hn h ih =>
    have hu : (∑ i ∈ s, g i) k ≤ 1 := by
      by_cases hk : k ∈ (∑ i ∈ s, g i).support
      · obtain ⟨i,hi,hk'⟩ := supp_sum hk
        rw [coordinate_single hs hi hk']
        exact (ih i hi).1
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact zero_le_one
    have hb : f k ≤ (W t)⁻¹ := by
      apply le_trans (h k)
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (W_pos t).le) hu
    exact ⟨hb.trans (inv_le_one_of_one_le₀ (by linarith [W_two t])), fun _ => hb⟩

/-- Combine children without further restriction. -/
theorem join {t : ℕ} (ht : 0 < t) {s : Finset ℕ} {g : ℕ → Vec} {r : ℕ → ℕ}
    (hc : s.card ≤ cap t) (hs : Successive s g) (hr : ∀ i ∈ s, Row (r i) (g i))
    (rule : Even t ∨ Coded t s g r) : Row t ((W t)⁻¹ • ∑ i ∈ s, g i) :=
  .node ht s g r hc hs hr rule
    (smul_nonneg (inv_nonneg.mpr (W_pos t).le) (sum_nonneg fun i hi => (hr i hi).nonneg)) le_rfl

theorem act_join (t : ℕ) (s : Finset ℕ) (g : ℕ → Vec) (x : Vec) :
    act ((W t)⁻¹ • ∑ i ∈ s, g i) x = (W t)⁻¹ * ∑ i ∈ s, act (g i) x := by
  rw [act_comm, map_smul, map_sum, smul_eq_mul]
  exact congrArg ((W t)⁻¹ * ·) (sum_congr rfl fun _ _ => act_comm _ _)

end Tree
end BL.Q8
end
