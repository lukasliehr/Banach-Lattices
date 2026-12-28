import Lean_Code.Dyadic.Trees.Rows

/-! # The norm on finitely supported sequences -/

open Finset Classical
noncomputable section

namespace BL.Q8
open BL.Q8.Tree

private def readings (x : Vec) : Set ℝ :=
  {a | ∃ t f, Row t f ∧ act f |x| = a}

def gauge (x : Vec) := sSup (readings x)

private theorem readings_nonempty (x : Vec) : (readings x).Nonempty :=
  ⟨_,0,0,Row.zero,rfl⟩

private theorem readings_bdd (x : Vec) : BddAbove (readings x) := by
  refine ⟨∑ i ∈ x.support, |x i|, ?_⟩
  rintro _ ⟨t,f,hf,rfl⟩
  rw [act_eq, supp_abs]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (abs_nonneg _) (hf.bound i).1

theorem gauge_le {x : Vec} {C : ℝ} (h : ∀ t f, Row t f → act f |x| ≤ C) :
    gauge x ≤ C := by
  apply csSup_le (readings_nonempty _)
  rintro _ ⟨t,f,hf,rfl⟩
  exact h t f hf

theorem gauge_le_pos {x : Vec} {C : ℝ} (hx : 0 ≤ x)
    (h : ∀ t f, Row t f → act f x ≤ C) : gauge x ≤ C :=
  gauge_le fun t f hf => by rw [abs_of_nonneg hx]; exact h t f hf

theorem reading_le {t f} (hf : Row t f) (x : Vec) : act f |x| ≤ gauge x :=
  le_csSup (readings_bdd x) ⟨t,f,hf,rfl⟩

theorem act_le {t f} (hf : Row t f) (x : Vec) : act f x ≤ gauge x :=
  (act_mono hf.nonneg (le_abs_self x)).trans (reading_le hf x)

theorem gauge_coord (x : Vec) (k : ℕ) : |x k| ≤ gauge x := by
  have h := reading_le (Row.leaf k (unit_nonneg _) le_rfl) x
  rwa [act_unit, abs_coord] at h

theorem gauge_nonneg (x : Vec) : 0 ≤ gauge x := (abs_nonneg _).trans (gauge_coord x 0)

@[simp] theorem gauge_zero : gauge 0 = 0 := by
  exact le_antisymm (gauge_le fun _ _ _ => by simp) (gauge_nonneg _)

@[simp] theorem gauge_eq_zero {x : Vec} : gauge x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    exact abs_eq_zero.mp (le_antisymm ((gauge_coord x i).trans h.le) (abs_nonneg _))
  · rintro rfl
    exact gauge_zero

theorem gauge_pos {x : Vec} (h : x ≠ 0) : 0 < gauge x :=
  (gauge_nonneg x).lt_of_ne (Ne.symm (mt gauge_eq_zero.mp h))

@[simp] theorem gauge_unit (k : ℕ) : gauge (unit k) = 1 := by
  apply le_antisymm
  · apply gauge_le_pos (unit_nonneg k)
    intro t f hf
    rw [act_comm, act_unit]
    exact (hf.bound k).1
  · simpa [unit] using gauge_coord (unit k) k

theorem gauge_solid {x y : Vec} (h : |x| ≤ |y|) : gauge x ≤ gauge y :=
  gauge_le fun _ _ hf => (act_mono hf.nonneg h).trans (reading_le hf y)

theorem gauge_mono {x y : Vec} (hx : 0 ≤ x) (h : x ≤ y) : gauge x ≤ gauge y :=
  gauge_solid (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)])

@[simp] theorem gauge_abs (x : Vec) : gauge |x| = gauge x := by
  exact le_antisymm (gauge_solid (abs_abs x).le) (gauge_solid (abs_abs x).ge)

theorem gauge_add (x y : Vec) : gauge (x+y) ≤ gauge x + gauge y := by
  apply gauge_le
  intro t f hf
  refine (act_mono hf.nonneg (abs_add_le ..)).trans ?_
  rw [map_add]
  exact add_le_add (reading_le hf _) (reading_le hf _)

theorem gauge_sum {ι : Type*} (s : Finset ι) (x : ι → Vec) :
    gauge (∑ i ∈ s, x i) ≤ ∑ i ∈ s, gauge (x i) :=
  Finset.le_sum_of_subadditive gauge gauge_zero.le gauge_add s x

@[simp] theorem gauge_smul (c : ℝ) (x : Vec) : gauge (c • x) = |c| * gauge x := by
  have bound (r : ℝ) (y : Vec) : gauge (r • y) ≤ |r| * gauge y := by
    refine gauge_le fun t f hf => ?_
    rw [abs_scale, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (reading_le hf y) (abs_nonneg _)
  refine le_antisymm (bound _ _) ?_
  by_cases hc : c = 0
  · simp [hc]
  have h := bound c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc, abs_inv] at h
  exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h

theorem gauge_mix {s : Finset ℕ} {x : ℕ → Vec} (h : Successive s x) (c : ℕ → ℝ) :
    gauge (∑ i ∈ s, c i • x i) = gauge (∑ i ∈ s, |c i| • |x i|) := by
  rw [← abs_mix h c, gauge_abs]

/-- A row supported on the given vector attaining any strict lower estimate. -/
theorem row_witness {x : Vec} (hx : 0 ≤ x) {a : ℝ} (h : a < gauge x) :
    ∃ t f, Row t f ∧ f.support ⊆ x.support ∧ a < act f x := by
  obtain ⟨_,⟨t,f,hf,rfl⟩,ha⟩ := exists_lt_of_lt_csSup (readings_nonempty x) h
  refine ⟨t,_,hf.mask x.support,?_,?_⟩
  · rw [Finsupp.support_filter]
    exact fun _ hi => (mem_filter.mp hi).2
  · rw [act_filter]
    rwa [abs_of_nonneg hx] at ha

theorem row_near (x : Vec) (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ t f, Row t f ∧ f.support ⊆ x.support ∧ gauge x - ε < act f x :=
  row_witness hx (sub_lt_self _ hε)

theorem gauge_normalize {x : Vec} (hx : 0 < gauge x) :
    gauge ((gauge x)⁻¹ • x) = 1 := by
  rw [gauge_smul, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']

theorem row_sparse {t f} (hf : Row t f) (ht : 0 < t)
    {x : Vec} (_hx : 0 ≤ x) {C : ℝ} (hC : gauge x ≤ C) :
    act f x ≤ (x.support.card : ℝ) * (C * (W t)⁻¹) := by
  rw [act_eq]
  calc
    _ ≤ ∑ _i ∈ x.support, C * (W t)⁻¹ := by
      refine sum_le_sum fun i _ => mul_le_mul ?_ ((hf.bound i).2 ht)
        (hf.nonneg i) ((gauge_nonneg _).trans hC)
      exact (le_abs_self _).trans ((gauge_coord _ _).trans hC)
    _ = _ := by simp

/-- Long averages permit zero summands. -/
def Average (x : Vec) (k : ℕ) (C : ℝ) : Prop :=
  0 < k ∧ ∃ y : ℕ → Vec, Successive (range k) y ∧
    (∀ i < k, 0 ≤ y i ∧ gauge (y i) ≤ C) ∧ x = (k : ℝ)⁻¹ • ∑ i ∈ range k, y i

end BL.Q8
end
