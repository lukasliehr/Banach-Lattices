import Lean_Code.Dyadic.Trees.Cross

/-! # Stopping the tree after a finite number of levels -/

open Finset Classical
noncomputable section
namespace BL.Q8
open BL.Q8.Tree

lemma Average.positive {z : Vec} {k : ℕ} {C : ℝ} (h : Average z k C) : 0 ≤ z := by
  obtain ⟨_,x,_,hb,rfl⟩ := h
  exact smul_nonneg (by positivity) (sum_nonneg fun i hi => (hb i (mem_range.mp hi)).1)

lemma Average.bound {z : Vec} {k : ℕ} {C : ℝ} (h : Average z k C) : gauge z ≤ C := by
  obtain ⟨hk,x,_,hb,rfl⟩ := h
  rw [gauge_smul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  exact (gauge_sum _ _).trans ((sum_le_sum (g := fun _ => C) fun i hi =>
    (hb i (mem_range.mp hi)).2).trans_eq (by simp))

theorem Average.low {z : Vec} {k : ℕ} {C : ℝ} (h : Average z k C) (hC : 0 ≤ C)
    {t f} (hf : Row t f) (ht : 0 < t) (hk : cap t ≤ k) :
    act f z ≤ 2 * C / W t := by
  obtain ⟨hk',x,hx,hb,rfl⟩ := h
  cases hf with
  | leaf => omega
  | node _ J g r hc hg hr _ _ hu =>
    have hsum : ∑ j ∈ J, act (g j) (∑ i ∈ range k, x i) ≤
        (((range k).card : ℝ) + J.card) * C + J.card * (0 : ℝ) := by
      apply sum_rows_bound hx hg hC
      intro j hj I hI
      rw [add_zero]
      exact (act_le (hr _ hj) _).trans ((gauge_sum ..).trans
        ((sum_le_sum (g := fun _ => C) fun i hi => (hb _ (mem_range.mp (hI hi))).2).trans_eq
          (by simp)))
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
    refine (act_mono_left (sum_nonneg (fun i hi => (hb _ (mem_range.mp hi)).1)) hu).trans ?_
    rw [act_join, inv_mul_le_iff₀ (W_pos _)]
    refine hsum.trans ?_
    rw [card_range, mul_zero, add_zero, mul_left_comm (W _), mul_div_cancel₀ _ (W_pos _).ne']
    have hJ : (J.card : ℝ) ≤ k := by exact_mod_cast hc.trans hk
    nlinarith

namespace Tree

def err (d : ℕ) (B : ℝ) := B / 2 ^ d

theorem err_le (d : ℕ) {B : ℝ} (hB : 0 ≤ B) : err d B ≤ B :=
  div_le_self hB (one_le_pow₀ (by norm_num))

theorem err_nonneg (d : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ err d B :=
  div_nonneg hB (by positivity)

private lemma step_arith {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hl : L ≤ 2 * B)
    (t d a b h : ℕ) (hb : b ≤ h) :
    (W t)⁻¹ * (((a : ℝ) + b) * (L + err d B) + b * (budget h d * B)) ≤
      a * (L / W t + err (d+1) B) + (budget h (d+1) : ℝ) * B := by
  have hw := W_pos t
  have he := err_nonneg d hB
  have hcost : (W t)⁻¹ * err d B ≤ err (d+1) B := by
    calc
      _ ≤ (2:ℝ)⁻¹ * err d B :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ hw (by norm_num)).mpr (W_two t)) he
      _ = _ := by unfold err; rw [pow_succ]; ring
  have hrest : (W t)⁻¹ * (L + err d B + budget h d * B) ≤
      ((budget h d : ℝ) + 3) * B := by
    refine (mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [W_two t]))).trans ?_
    linarith [err_le d hB]
  calc
    _ = a * (L / W t + (W t)⁻¹ * err d B) +
      b * ((W t)⁻¹ * (L + err d B + budget h d * B)) := by ring
    _ ≤ a * (L / W t + err (d+1) B) +
      h * (((budget h d : ℝ) + 3) * B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcost) (by positivity))
        (mul_le_mul (Nat.cast_le.mpr hb) hrest (by positivity) (by positivity))
    _ ≤ _ := by
      rw [budget]
      push_cast
      linarith


/-- The sum estimate required at all roots at or above the stopping rank. -/
def High (s : ℕ) (I : Finset ℕ) (x : ℕ → Vec) (L B : ℝ) : Prop :=
  ∀ t, s ≤ t → ∀ f, Row t f → ∀ F ⊆ I,
    act f (∑ i ∈ F, x i) ≤ (F.card : ℝ) * L + B

private lemma leaf_bound {I : Finset ℕ} {x : ℕ → Vec} {B : ℝ}
    (hx : Successive I x) (hb : ∀ i ∈ I, 0 ≤ x i ∧ gauge (x i) ≤ B)
    (hB : 0 ≤ B) {f} (hf : Row 0 f) : act f (∑ i ∈ I, x i) ≤ B := by
  cases hf with
  | leaf k _ h =>
    refine (act_mono_left (sum_nonneg fun i hi => (hb i hi).1) h).trans ?_
    rw [act_unit]
    by_cases hk : k ∈ (∑ i ∈ I, x i).support
    · obtain ⟨i,hi,hk'⟩ := supp_sum hk
      rw [coordinate_single hx hi hk']
      exact (le_abs_self _).trans ((gauge_coord _ _).trans (hb i hi).2)
    · rw [Finsupp.notMem_support_iff.mp hk]
      exact hB
  | node ht => omega

private lemma low_bound {I : Finset ℕ} {x : ℕ → Vec} {s : ℕ} {L B : ℝ}
    (hx : Successive I x) (hb : ∀ i ∈ I, 0 ≤ x i ∧ gauge (x i) ≤ B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hl : L ≤ 2 * B) (d : ℕ)
    (ih : ∀ F ⊆ I, ∀ t f, Row t f →
      act f (∑ i ∈ F, x i) ≤ F.card * (L + err d B) + budget (cap (s-1)) d * B)
    {t f} (hf : Row t f) (ht : 0 < t) (hts : t < s) :
    act f (∑ i ∈ I, x i) ≤ I.card * (L / W t + err (d+1) B) +
      budget (cap (s-1)) (d+1) * B := by
  cases hf with
  | leaf => omega
  | node _ J g r hc hg hr _ _ hu =>
    refine (act_mono_left (sum_nonneg (fun i hi => (hb i hi).1)) hu).trans ?_
    rw [act_join]
    have hsum := sum_rows_bound hx hg (add_nonneg hL (err_nonneg d hB))
      (fun j hj F hF => ih F hF _ _ (hr j hj))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (W_pos _).le)).trans
      (step_arith hB hL hl t d _ _ _ (hc.trans (cap_strict.monotone (by omega))))

private lemma stop_aux {I : Finset ℕ} {x : ℕ → Vec} {s : ℕ} {L B : ℝ}
    (hx : Successive I x) (hb : ∀ i ∈ I, 0 ≤ x i ∧ gauge (x i) ≤ B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hl : L ≤ 2 * B) (h : High s I x L B) (d : ℕ) :
    ∀ F ⊆ I, ∀ t f, Row t f →
      act f (∑ i ∈ F, x i) ≤ F.card * (L + err d B) + budget (cap (s-1)) d * B := by
  induction d with
  | zero =>
    intro F hF t f hf
    have hu : gauge (∑ i ∈ F, x i) ≤ (F.card : ℝ) * B :=
      (gauge_sum ..).trans ((sum_le_sum (g := fun _ => B) fun i hi =>
        (hb i (hF hi)).2).trans_eq (by simp))
    refine (act_le hf _).trans (hu.trans ?_)
    simp only [err, pow_zero, div_one]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  | succ d ih =>
    intro F hF t f hf
    have hxs : Successive F x := fun i hi j hj => hx _ (hF hi) _ (hF hj)
    have hbs := fun i (hi : i ∈ F) => hb i (hF hi)
    have he := err_nonneg (d+1) hB
    have hb' : B ≤ budget (cap (s-1)) (d+1) * B :=
      le_mul_of_one_le_left hB (by exact_mod_cast budget_pos _ _)
    by_cases ht : t = 0
    · subst t
      exact (leaf_bound hxs hbs hB hf).trans
        (hb'.trans (le_add_of_nonneg_left (by positivity)))
    rcases lt_or_ge t s with hlt | hge
    · have hlow := low_bound hxs hbs hB hL hl d
        (s := s) (fun G hG => ih _ (hG.trans hF)) hf (Nat.pos_of_ne_zero ht) hlt
      exact hlow.trans (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_self hL (by linarith [W_two t])) le_rfl) (by positivity)) le_rfl)
    · exact (h t hge f hf F hF).trans (add_le_add (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right he) (by positivity)) hb')


private lemma stop_arith {B : ℝ} (hB : 0 ≤ B) {s : ℕ} (hs : 0 < s) (L : ℝ) :
    (cap s : ℝ) * (L + err (m s ^ 2) B) + budget (cap (s-1)) (m s ^ 2) * B ≤
      (cap s : ℝ) * (L + 2 * B / W s ^ 2) := by
  have hw := W_pos s
  have he : err (m s ^ 2) B ≤ B / W s ^ 2 := by
    apply div_le_div_of_nonneg_left hB (by positivity)
    unfold W
    exact_mod_cast (Nat.lt_two_pow_self (n := m s ^ 2)).le
  have hbudget : (budget (cap (s-1)) (m s ^ 2) : ℝ) * B ≤ (cap s : ℝ) * (B / W s ^ 2) := by
    have hc : W s ^ 2 * budget (cap (s-1)) (m s ^ 2) ≤ (cap s : ℝ) := by
      unfold W
      exact_mod_cast cap_budget hs
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc hB]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity))
    hbudget).trans_eq ?_
  ring

theorem stop {I : Finset ℕ} {x : ℕ → Vec} {s : ℕ} {L B : ℝ}
    (hs : 0 < s) (hn : I.card = cap s) (hx : Successive I x)
    (hb : ∀ i ∈ I, 0 ≤ x i ∧ gauge (x i) ≤ B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hl : L ≤ 2 * B) (h : High s I x L B) :
    gauge ((W s / (cap s : ℝ)) • ∑ i ∈ I, x i) ≤ W s * (L + 2 * B / W s ^ 2) ∧
    ∀ t f, Row t f → 0 < t → t < s →
      act f ((W s / (cap s : ℝ)) • ∑ i ∈ I, x i) ≤ W s * (L / W t + 2 * B / W s ^ 2) := by
  have hw := W_pos s
  have hc : 0 < (cap s : ℝ) := by exact_mod_cast cap_pos s
  have hscale (a : ℝ) : W s / (cap s : ℝ) * (cap s * a) = W s * a := by
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  constructor
  · rw [gauge_smul, abs_of_nonneg (by positivity : 0 ≤ W s / (cap s : ℝ))]
    refine le_trans ?_ (hscale _).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply gauge_le_pos (sum_nonneg fun i hi => (hb i hi).1)
    intro t f hf
    have hu := stop_aux hx hb hB hL hl h (m s ^ 2) I Subset.rfl t f hf
    rw [hn] at hu
    exact hu.trans (stop_arith hB hs L)
  · intro t f hf ht hts
    rw [map_smul, smul_eq_mul]
    refine le_trans ?_ (hscale _).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu := low_bound hx hb hB hL hl (m s ^ 2 - 1)
      (stop_aux hx hb hB hL hl h _) hf ht hts
    rw [hn, Nat.sub_add_cancel (by have := m_two s; nlinarith : 1 ≤ m s ^ 2)] at hu
    exact hu.trans (stop_arith hB hs _)

end Tree
end BL.Q8
end
