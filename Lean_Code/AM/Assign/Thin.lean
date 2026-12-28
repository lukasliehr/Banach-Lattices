import Lean_Code.AM.Assign.Defs
import Lean_Code.AM.Selection.Tree
import Lean_Code.AM.Selection.Rows

/-!
# Uniform smallness away from the diagonal

The selected rows are kept in disjoint successive intervals. Earlier
sample points lie in a tail of the limiting row; a finite-coordinate
comparison controls their total mass. A tail estimate on the chosen
row controls all later sample points at once.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q1.Assign

private theorem finite_tail {x : ℕ → ℝ} {M ε : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ s : Finset ℕ, ∑ i ∈ s, x i ≤ M) (he : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) → ∑ i ∈ s, x i < ε := by
  have hs := summable_of_sum_le (f := x) hx hb
  obtain ⟨s₀, h₀⟩ := eventually_atTop.mp
    (hs.hasSum.eventually_const_lt (sub_lt_self (∑' i, x i) he))
  obtain ⟨N, hN⟩ := s₀.exists_nat_subset_range
  refine ⟨N, ?_⟩
  intro s h
  have hd : Disjoint s₀ s := Finset.disjoint_left.mpr fun i hi hi' =>
    (Finset.mem_range.mp (hN hi)).not_ge (h i hi')
  have hu := hs.sum_le_tsum (s₀ ∪ s) (fun i _ => hx i)
  rw [Finset.sum_union hd] at hu
  have h₀' : (∑' i, x i) - ε < ∑ i ∈ s₀, x i := h₀ s₀ le_rfl
  linarith

private theorem split_estimate {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {N L U : ℕ} {ε : ℝ}
    (hl : ∑ i ∈ (Finset.range L).filter (fun i => N ≤ i), f i < ε/2)
    (hu : ∀ t : Finset ℕ, (∀ i ∈ t, U ≤ i) → ∑ i ∈ t, f i < ε/2)
    (s : Finset ℕ) (h : ∀ i ∈ s, N ≤ i ∧ (i < L ∨ U ≤ i)) :
    ∑ i ∈ s, f i ≤ ε := by
  have hsub : s.filter (· < L) ⊆ (Finset.range L).filter (fun i => N ≤ i) := by
    intro i hi
    obtain ⟨his,hlt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (h i his).1⟩
  have h₁ := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => hf i)).trans_lt hl
  have h₂ := hu (s.filter (fun i => ¬ i < L)) fun i hi =>
    (h i (Finset.mem_filter.mp hi).1).2.resolve_left (Finset.mem_filter.mp hi).2
  rw [← Finset.sum_filter_add_sum_filter_not s (· < L)]
  linarith

/-- Thin a prescribed infinite path with a single error tolerance. -/
theorem thin (ξ : Q5.Branch) {w : ℕ → ℕ → ℝ} {C ε : ℝ} (hw : ∀ n l, 0 ≤ w n l)
    (hc : ∀ n (s : Finset ℕ), ∑ l ∈ s, w n l ≤ C) (he : 0 < ε) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ range r ⊆ Q5.Select.path ξ ∧
      ∀ n ∈ range r, ∀ s : Finset ℕ, (∀ l ∈ s, l ∈ range r ∧ l ≠ n) →
        ∑ l ∈ s, w n l ≤ ε := by
  obtain ⟨u, hu, hξ⟩ := Q5.Select.path_sequence ξ
  have hnorm (n l : ℕ) : ‖w (u n) l‖ ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hw (u n) l)] using hc (u n) {l}
  obtain ⟨q, a, hq, ha⟩ := Q5.Select.diagonal (w ∘ u) hnorm
  let d := u ∘ q
  have hd : StrictMono d := hu.comp hq
  have ha0 (l : ℕ) : 0 ≤ a l := ge_of_tendsto' (ha l) fun _ => hw _ _
  have hab (s : Finset ℕ) : ∑ l ∈ s, a l ≤ C :=
    le_of_tendsto' (tendsto_finsetSum s fun i _ => ha i) fun n => hc (d n) s
  obtain ⟨N, hN⟩ := finite_tail ha0 hab (half_pos he)
  let early (L : ℕ) := (Finset.range L).filter (fun l => N ≤ l)
  have pick (L : ℕ) : ∃ n, L ≤ d n ∧ ∑ l ∈ early L, w (d n) l < ε / 2 := by
    have hlim : Tendsto (fun n => ∑ l ∈ early L, w (d n) l) atTop
        (𝓝 (∑ l ∈ early L, a l)) := tendsto_finsetSum _ (fun i _ => ha i)
    have hlt := hN (early L) (fun _ h => (Finset.mem_filter.mp h).2)
    exact ((hd.tendsto_atTop.eventually (eventually_ge_atTop L)).and
      (hlim.eventually_lt_const hlt)).exists
  choose p hp hmass using pick
  have next (L : ℕ) : ∃ M, d (p L) < M ∧ ∀ s : Finset ℕ,
      (∀ i ∈ s, M ≤ i) → ∑ i ∈ s, w (d (p L)) i < ε / 2 := by
    obtain ⟨m, hm⟩ := finite_tail (hw (d (p L))) (hc _) (half_pos he)
    exact ⟨max (d (p L) + 1) m, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      fun s hs => hm s (fun i hi => (le_max_right _ _).trans (hs i hi))⟩
  choose stop hstop htail using next
  let L : ℕ → ℕ := Nat.rec N (fun _ R => stop R)
  let r (j : ℕ) := d (p (L j))
  have hlo (j : ℕ) : L j ≤ r j := hp (L j)
  have hhi (j : ℕ) : r j < L (j+1) := hstop (L j)
  have hm : StrictMono L := strictMono_nat_of_lt_succ fun j => (hlo j).trans_lt (hhi j)
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun j => (hhi j).trans_le (hlo (j+1))
  refine ⟨r, hr, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact hξ (q (p (L j)))
  rintro _ ⟨j,rfl⟩ s hs
  refine split_estimate (N := N) (L := L j) (U := L (j+1)) (hw (r j))
    (hmass (L j)) (htail (L j)) s ?_
  intro l hl
  obtain ⟨⟨k, rfl⟩, hne⟩ := hs l hl
  refine ⟨(hm.monotone (Nat.zero_le k)).trans (hlo k), ?_⟩
  rcases lt_or_gt_of_ne (show k ≠ j from fun h => hne (congrArg r h)) with hk | hk
  · exact Or.inl ((hhi k).trans_le (hm.monotone hk))
  · exact Or.inr ((hm.monotone hk).trans (hlo k))

/-- The diagonal pair with smallest mass obeys the average bound. -/
theorem small_pair {N : ℕ} (hN : 0 < N) (t : Data N) (n : ℕ) :
    ∃ k : Fin N, t.m n n (some (k, 0)) + t.m n n (some (k, 1)) ≤ t.C / N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hu : ∑ i, t.m n n i ≤ t.C := by simpa using t.bound n {n}
  rw [Fintype.sum_option, Fintype.sum_prod_type] at hu
  simp_rw [Fin.sum_univ_two] at hu
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    mul_div_cancel₀ _ hn] at hlt
  linarith [t.nonneg n n none]

end BL.Q1.Assign
