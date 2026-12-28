import Lean_Code.AM.Selection.Rows
import Lean_Code.AM.Selection.Tree

/-!
# Countably many exceptional branches

Select convergence of the mass in every finite prefix cone. The infimum
of these limiting masses along each branch gives a summable family, by
separating every finite set of branches at one common depth. Off its
countable support all bounded tests carried by the branch tend to zero.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

theorem limit_subtract {a : ℕ → Row} {M : ℝ} (ha : Bounded a M)
    {u : Row} (hu : ∀ l, Tendsto (fun n => a n l) atTop (𝓝 (u l))) :
    (Summable fun l => ‖u l‖) ∧ Bounded (fun n => a n - u) (2 * M) := by
  have hf (s : Finset ℕ) : ∑ l ∈ s, ‖u l‖ ≤ M := by
    refine le_of_tendsto' (tendsto_finsetSum s fun i _ => (hu i).norm) fun n => ?_
    exact ((ha.summ n).sum_le_tsum s (fun _ _ => norm_nonneg _)).trans (ha.total n)
  have hs := summable_of_sum_le (f := fun l => ‖u l‖) (fun _ => norm_nonneg _) hf
  have he (n l : ℕ) : ‖(a n - u) l‖ ≤ ‖a n l‖ + ‖u l‖ := norm_sub_le (a n l) (u l)
  have hsum (n : ℕ) : Summable fun l => ‖(a n - u) l‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (he n)
      ((ha.summ n).add hs)
  refine ⟨hs, hsum, fun n => ?_⟩
  have h := (hsum n).tsum_le_tsum (he n) ((ha.summ n).add hs)
  rw [(ha.summ n).tsum_add hs] at h
  exact h.trans ((add_le_add (ha.total n) (hs.tsum_le_of_sum_le hf)).trans_eq (two_mul M).symm)

theorem c0_limit {a : ℕ → Row} {M : ℝ} (ha : Bounded a M)
    (hz : ∀ l, Tendsto (fun n => a n l) atTop (𝓝 0)) {y : Row}
    (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => pairing (a n) y) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hy.cauchySeq.isBounded_range.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ (mem_range_self 0))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hM := ha.nonneg
  let δ := ε / (4 * (M+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hy δ hd)
  have hs : Tendsto (fun n => 2 * R * mass (a n) (Iio N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (mass_initial hz N).const_mul (2 * R)
  filter_upwards [hs.eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, pairing]
  have hbound : |∑' l, a n l ⬝ᵥ y l| ≤
      2 * R * mass (a n) (Iio N) + 2 * δ * mass (a n) univ := by
    apply sum_control (ha.summ n) _ _ (by positivity) (by positivity)
    · intro l _
      exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hR _ (mem_range_self l)) (by norm_num)) (norm_nonneg _))
    · intro l hl _
      have hyl : ‖y l‖ < δ := by simpa using hN l (le_of_not_gt hl)
      exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hyl.le (by norm_num)) (norm_nonneg _))
    · exact fun _ _ h => (h (mem_univ _)).elim
  have ht := mul_le_mul_of_nonneg_left ((mass_le (ha.summ n) univ).trans
    ((ha.total n).trans (le_add_of_nonneg_right zero_le_one))) (show 0 ≤ 2 * δ by positivity)
  have he : 2 * δ * (M + 1) = ε / 2 := by
    unfold δ
    have hpos : 0 < M + 1 := by positivity
    field_simp
    ring
  exact hbound.trans_lt (by linarith)

private theorem sum_mass_le {a : Row} (ha : Summable fun l => ‖a l‖) (s : Finset Branch)
    (k : ℕ) (hk : ∀ ξ ∈ s, ∀ η ∈ s, ξ ≠ η → Disjoint (cone (stem ξ k)) (cone (stem η k))) :
    ∑ ξ ∈ s, mass a (cone (stem ξ k)) ≤ ∑' l, ‖a l‖ := by
  classical
  let f (ξ : Branch) := (cone (stem ξ k)).indicator fun l => ‖a l‖
  have hs (ξ : Branch) (_ : ξ ∈ s) : Summable (f ξ) := restricted ha _
  change (∑ ξ ∈ s, ∑' l, f ξ l) ≤ _
  rw [← Summable.tsum_finsetSum hs]
  apply (summable_sum hs).tsum_le_tsum _ ha
  intro l
  by_cases h : ∃ ξ ∈ s, l ∈ cone (stem ξ k)
  · obtain ⟨ξ, hξ, hl⟩ := h
    rw [Finset.sum_eq_single_of_mem ξ hξ]
    · exact (indicator_of_mem hl _).le
    · intro η hη hne
      exact indicator_of_notMem (fun hy => disjoint_left.mp (hk η hη ξ hξ hne) hy hl) _
  · push Not at h
    rw [Finset.sum_eq_zero (fun ξ hξ => indicator_of_notMem (h ξ hξ) _)]
    exact norm_nonneg _

/-- After passing to a subsequence, a countable exceptional set suffices
for all future patterns, independently of their colors and supports. -/
theorem exceptions {a : ℕ → Row} {M : ℝ} (ha : Bounded a M)
    (hz : ∀ l, Tendsto (fun n => a n l) atTop (𝓝 0)) :
    ∃ (r : ℕ → ℕ) (H : Set Branch), StrictMono r ∧ H.Countable ∧
      ∀ η ∉ H, ∀ y : Row, (∀ l, ‖y l‖ ≤ 1) → (∀ l ∉ path η, y l = 0) →
        Tendsto (fun n => pairing (a (r n)) y) atTop (𝓝 0) := by
  let m (n : ℕ) (w : Word) := mass (a n) (cone w)
  have hm (n : ℕ) (w : Word) : ‖m n w‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _)]
    exact (mass_le (ha.summ n) _).trans (ha.total n)
  obtain ⟨r,g,hr,hg⟩ := diagonal m hm
  have hgn (w : Word) : 0 ≤ g w := ge_of_tendsto' (hg w) (fun _ => mass_nonneg _ _)
  let weight (ξ : Branch) := ⨅ k, g (stem ξ k)
  have hw (ξ : Branch) (k : ℕ) : weight ξ ≤ g (stem ξ k) :=
    ciInf_le (show BddBelow (range fun j => g (stem ξ j)) by
      exact ⟨0, by rintro _ ⟨j,rfl⟩; exact hgn _⟩) k
  have hsum : Summable weight := by
    apply summable_of_sum_le (c := M) (fun _ => Real.iInf_nonneg fun _ => hgn _)
    intro s
    obtain ⟨k, hk⟩ := separate s
    refine (Finset.sum_le_sum (fun ξ _ => hw ξ k)).trans ?_
    refine le_of_tendsto' (tendsto_finsetSum s (fun ξ _ => hg (stem ξ k))) fun n => ?_
    exact (sum_mass_le (ha.summ (r n)) s k hk).trans (ha.total _)
  refine ⟨r, Function.support weight, hr, hsum.countable_support, ?_⟩
  intro η hη y hy hy0
  have he : weight η = 0 := Function.notMem_support.mp hη
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt
    (show (⨅ j, g (stem η j)) < ε / 4 from he.trans_lt (by positivity))
  obtain ⟨N,hN⟩ := path_tail η k
  filter_upwards [(hg _).eventually_lt_const hk,
    ((mass_initial hz N).comp hr.tendsto_atTop).eventually_lt_const
      (show 0 < ε / 4 by positivity)] with n hn hn'
  rw [Real.dist_eq, sub_zero, pairing]
  have h : |∑' l, a (r n) l ⬝ᵥ y l| ≤
      2 * mass (a (r n)) (Iio N) + 2 * mass (a (r n)) (cone (stem η k)) := by
    refine sum_control (ha.summ _) _ _ (by norm_num) (by norm_num)
      (fun l _ => dot_unit (hy l)) (fun l _ _ => dot_unit (hy l)) ?_
    intro l hl hl'
    have hpath : l ∉ path η := fun hmem => hl' (hN l hmem (le_of_not_gt hl))
    simp [hy0 l hpath]
  change mass (a (r n)) (cone (stem η k)) < ε / 4 at hn
  change mass (a (r n)) (Iio N) < ε / 4 at hn'
  exact h.trans_lt (by linarith)

end BL.Q5.Select
