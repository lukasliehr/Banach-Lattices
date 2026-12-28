import Lean_Code.Dyadic.Trees.OneSided

/-! # Lower estimates from even roots -/

open Finset Classical
noncomputable section
namespace BL.Q8
open BL.Q8.Tree

/-- Near-norming rows on successive supports with no extraneous coordinates. -/
theorem norming_rows {I : Finset ℕ} {x : ℕ → Vec} (hx : Successive I x)
    (hpos : ∀ i ∈ I, 0 ≤ x i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℕ → Vec) (r : ℕ → ℕ), Successive I g ∧
      (∀ i ∈ I, Row (r i) (g i)) ∧ ∀ i ∈ I, gauge (x i) - ε < act (g i) (x i) := by
  choose! r g hr hg ha using fun i (hi : i ∈ I) => row_near _ (hpos i hi) hε
  exact ⟨g,r,fun i hi j hj hij => (hx i hi j hj hij).subset (hg i hi) (hg j hj),
    hr,ha⟩

theorem row_sum_bound {s : ℕ} {I : Finset ℕ} {g : ℕ → Vec} {r : ℕ → ℕ}
    (hs : 0 < s) (he : Even s) (hn : I.card ≤ cap s)
    (hg : Successive I g) (hr : ∀ i ∈ I, Row (r i) (g i)) (x : Vec) :
    act (∑ i ∈ I, g i) x ≤ W s * gauge x := by
  have h := act_le (join hs hn hg hr (Or.inl he)) x
  rw [act_comm, map_smul, smul_eq_mul, act_comm, inv_mul_le_iff₀ (W_pos s)] at h
  exact h

theorem free_lower_pos {s : ℕ} {I : Finset ℕ} {x : ℕ → Vec}
    (hs : 0 < s) (he : Even s) (hn : I.card ≤ cap s)
    (hx : Successive I x) (hpos : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, gauge (x i)) ≤ W s * gauge (∑ i ∈ I, x i) := by
  by_contra! h
  let δ := (∑ i ∈ I, gauge (x i)) - W s * gauge (∑ i ∈ I, x i)
  have hδ : 0 < δ := sub_pos.mpr h
  let ε := δ / (I.card+1 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨g,r,hg,hr,ha⟩ := norming_rows hx hpos hε
  have hlow : ∑ i ∈ I, (gauge (x i) - ε) ≤ W s * gauge (∑ i ∈ I, x i) := by
    refine le_trans ?_ (row_sum_bound hs he hn hg hr _)
    rw [act_comm,map_sum]
    refine sum_le_sum fun i hi => ?_
    rw [act_comm]
    exact (ha i hi).le.trans (act_mono (hr i hi).nonneg (single_le_sum hpos hi))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hlow
  have hh : ((I.card : ℝ) + 1) * ε = δ := mul_div_cancel₀ _ (by positivity)
  unfold δ at hh
  linarith

theorem free_lower {s : ℕ} {I : Finset ℕ} {x : ℕ → Vec}
    (hs : 0 < s) (he : Even s) (hn : I.card ≤ cap s) (hx : Successive I x) :
    (∑ i ∈ I, gauge (x i)) ≤ W s * gauge (∑ i ∈ I, x i) := by
  have h : Successive I (fun i => |x i|) := by
    intro i hi j hj hij
    simpa only [Before,supp_abs] using hx i hi j hj hij
  have hu := free_lower_pos hs he hn h (fun i _ => abs_nonneg _)
  rw [← abs_sum hx, gauge_abs] at hu
  simpa only [gauge_abs] using hu

private lemma low_even_rank (k : ℕ) (hk : 0 < k) :
    ∃ s, 0 < s ∧ Even s ∧ k ≤ cap s ∧ W s ≤ 4 * Real.logb 2 ((k:ℝ)+1) := by
  have hex : ∃ n : ℕ, k ≤ cap (2*(n+1)) :=
    ⟨k,le_trans (show k ≤ 2*(k+1) by omega) (cap_strict.id_le _)⟩
  let n := Nat.find hex
  refine ⟨2*(n+1),by omega,even_two_mul _, Nat.find_spec hex, ?_⟩
  have hlog : 1 ≤ Real.logb 2 ((k:ℝ)+1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast (show 2 ≤ k+1 by omega)
  by_cases hn : n = 0
  · rw [hn]
    have he : W (2*(0+1)) = 4 := by norm_num [W,m]
    linarith
  have hprev : cap (2*((n-1)+1)) < k := lt_of_not_ge
    (Nat.find_min hex (m := n-1) (show n-1 < n by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hprev
  have hc : 2 ^ m (2*n+2) < k := (cap_large (by omega : 0 < 2*n)).trans_lt hprev
  have hlog' : W (2*(n+1)) ≤ Real.logb 2 ((k:ℝ)+1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), W, Real.rpow_natCast,
      show 2*(n+1) = 2*n+2 by omega]
    exact_mod_cast (hc.le.trans (Nat.le_succ _))
  linarith

theorem logarithmic_lower {I : Finset ℕ} {x : ℕ → Vec} (hx : Successive I x) :
    (∑ i ∈ I, gauge (x i)) ≤ 4 * Real.logb 2 ((I.card : ℝ)+1) *
      gauge (∑ i ∈ I, x i) := by
  rcases Nat.eq_zero_or_pos I.card with h | h
  · simp [card_eq_zero.mp h]
  obtain ⟨s,hs,he,hn,hw⟩ := low_even_rank I.card h
  exact (free_lower hs he hn hx).trans (mul_le_mul_of_nonneg_right hw (gauge_nonneg _))

end BL.Q8
end
