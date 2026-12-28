import Mathlib

/-!
Geometric selection of peaks on the unit interval.

The only analytic input is stabilization along decreasing peaks. The countable
choice of bumps lets us hold the first function fixed at infinitely many points.
-/

namespace BL.Q7

local notation "I" => Set.Icc (0 : ℝ) 1

private noncomputable def capSeq (u : ℕ → C(I, ℝ)) : ℕ → C(I, ℝ)
  | 0 => 1
  | n + 1 => capSeq u n ⊓ u n

/-- At each time there are countably many possible peaks. Their nonzero
sets shrink to their distinguished points. -/
private theorem peakFamily :
    ∃ h : I → ℕ → C(I, ℝ),
      (∀ n, (Set.range fun t => h t n).Countable) ∧
      (∀ t, Antitone (h t)) ∧
      (∀ t n, 0 ≤ h t n ∧ h t n ≤ 1 ∧ h t n t = 1) ∧
      ∀ t r, 0 < r → ∃ n : ℕ, ∀ k ≥ n, ∀ x, h t k x ≠ 0 → dist x t < r := by
  let ρ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hρ (n : ℕ) : 0 < ρ n := by unfold ρ; positivity
  let c := TopologicalSpace.denseSeq I
  have hc (t : I) (n : ℕ) : ∃ j, dist t (c j) < ρ n :=
    Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq I) t (ρ n) (hρ n)
  choose j hj using hc
  have bump (n i : ℕ) : ∃ u : C(I, ℝ), 0 ≤ u ∧ u ≤ 1 ∧
      (∀ x, dist x (c i) < ρ n → u x = 1) ∧
      ∀ x, u x ≠ 0 → dist x (c i) < 2 * ρ n := by
    have hd : Disjoint (Metric.ball (c i) (2 * ρ n))ᶜ (Metric.closedBall (c i) (ρ n)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => hx ?_
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx') (by linarith [hρ n]))
    obtain ⟨u, hz, ho, hu⟩ := exists_continuous_zero_one_of_isClosed
      Metric.isOpen_ball.isClosed_compl Metric.isClosed_closedBall hd
    refine ⟨u, fun x => (hu x).1, fun x => (hu x).2, ?_, ?_⟩
    · exact fun x hx => ho (Metric.mem_closedBall.mpr hx.le)
    · intro x hx
      by_contra h
      exact hx (hz (show x ∉ Metric.ball (c i) (2 * ρ n) from h))
  choose u hu0 hu1 huo huz using bump
  let h (t : I) := capSeq fun n => u n (j t n)
  have ha (t : I) : Antitone (h t) := by
    apply antitone_nat_of_succ_le
    intro n
    exact inf_le_left
  have hb (t : I) (n : ℕ) : 0 ≤ h t n ∧ h t n ≤ 1 ∧ h t n t = 1 := by
    induction n with
    | zero => simp [h, capSeq]
    | succ n ih =>
      change 0 ≤ h t n ⊓ u n (j t n) ∧ h t n ⊓ u n (j t n) ≤ 1 ∧
        (h t n ⊓ u n (j t n)) t = 1
      refine ⟨le_inf ih.1 (hu0 _ _), inf_le_of_left_le ih.2.1, ?_⟩
      rw [ContinuousMap.inf_apply, ih.2.2, huo _ _ _ (hj t n), inf_idem]
  refine ⟨h, ?_, ha, hb, ?_⟩
  · intro n
    induction n with
    | zero => simp [h, capSeq]
    | succ n ih =>
      refine (ih.image2 (Set.countable_range (u n)) (· ⊓ ·)).mono ?_
      rintro _ ⟨t, rfl⟩
      exact Set.mem_image2.mpr ⟨h t n, ⟨t, rfl⟩, u n (j t n), ⟨j t n, rfl⟩, rfl⟩
  · intro t r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < r / 3 by positivity)
    change ρ n < r / 3 at hn
    refine ⟨n + 1, ?_⟩
    intro k hk x hx
    have hle : h t k ≤ u n (j t n) := (ha t hk).trans inf_le_right
    have hpos : 0 < h t k x := lt_of_le_of_ne ((hb t k).1 x) (Ne.symm hx)
    have hux : u n (j t n) x ≠ 0 := (hpos.trans_le (hle x)).ne'
    linarith [huz _ _ _ hux, hj t n, dist_triangle_right x t (c (j t n))]

private theorem infinitePeakFiber (h : I → ℕ → C(I, ℝ))
    (hc : ∀ n, (Set.range fun t => h t n).Countable) (b : I → ℕ) :
    ∃ g, {t : I | h t (b t) = g}.Infinite := by
  by_contra hn
  have hfin (g : C(I, ℝ)) : {t : I | h t (b t) = g}.Countable := by
    apply Set.Finite.countable
    exact Set.not_infinite.mp fun hf => hn ⟨g, hf⟩
  have hall : (Set.univ : Set I).Countable := by
    refine ((Set.countable_iUnion hc).biUnion fun g _ => hfin g).mono ?_
    intro t _
    refine Set.mem_iUnion.mpr ⟨h t (b t), Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨b t, t, rfl⟩
  have hreal : (Set.Icc (0 : ℝ) 1).Countable := by
    refine (hall.image Subtype.val).mono ?_
    exact fun x hx => ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
  exact not_le.mpr zero_lt_one (Cardinal.Real.Icc_countable_iff.mp hreal)

/-- On an infinite set, obtain disjoint relative neighborhoods first.
Halving their radii gives disjoint balls even in the ambient space. -/
private theorem separatedPoints (S : Set I) (hS : S.Infinite) :
    ∃ (t : ℕ → I) (r : ℕ → ℝ), (∀ i, t i ∈ S) ∧ (∀ i, 0 < r i) ∧
      ∀ i j, i ≠ j → r i + r j ≤ dist (t i) (t j) := by
  let _ : Infinite S := hS.to_subtype
  obtain ⟨U, hU, hopen, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint S
  choose t ht using fun i => (hU i).nonempty
  choose d hd0 hsub using fun i => Metric.isOpen_iff.mp (hopen i) (t i) (ht i)
  have sep (i j : ℕ) (hij : i ≠ j) : d i ≤ dist (t j) (t i) := by
    by_contra! hji
    exact Set.disjoint_left.mp (hd hij) (hsub i (Metric.mem_ball.mpr hji)) (ht j)
  refine ⟨fun i => (t i : I), fun i => d i / 2, fun i => (t i).property,
    fun i => half_pos (hd0 i), ?_⟩
  intro i j hij
  change d i / 2 + d j / 2 ≤ dist (t i) (t j)
  have hi := sep i j hij
  rw [dist_comm] at hi
  linarith [sep j i hij.symm]

private theorem sum_bound_of_separated (f : ℕ → C(I, ℝ)) (t : ℕ → I) (r : ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → r i + r j ≤ dist (t i) (t j))
    (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hs : ∀ i x, f i x ≠ 0 → dist x (t i) < r i) :
    ∀ s : Finset ℕ, ∑ i ∈ s, |f i| ≤ 1 := by
  intro s
  refine ContinuousMap.le_def.mpr fun x => ?_
  rw [ContinuousMap.sum_apply, ContinuousMap.one_apply]
  by_cases hx : ∃ i ∈ s, f i x ≠ 0
  · obtain ⟨i, hi, hix⟩ := hx
    have hzero (j : ℕ) (_hj : j ∈ s) (hji : j ≠ i) : |f j| x = 0 := by
      rw [ContinuousMap.abs_apply, abs_eq_zero]
      by_contra hjx
      exact (not_lt.mpr (hsep j i hji))
        ((dist_triangle_left (t j) (t i) x).trans_lt (add_lt_add (hs j x hjx) (hs i x hix)))
    rw [Finset.sum_eq_single_of_mem i hi hzero, abs_of_nonneg (hb i).1]
    exact (hb i).2 x
  · push Not at hx
    rw [Finset.sum_eq_zero (fun i hi => by rw [ContinuousMap.abs_apply, hx i hi, abs_zero])]
    exact zero_le_one

/-- Select one common first peak and a sequence of subsequent peaks with
pairwise disjoint nonzero sets. -/
theorem peaks (P : I → C(I, ℝ) → C(I, ℝ) → Prop)
    (hP : ∀ (t : I) (h : ℕ → C(I, ℝ)), Antitone h →
      (∀ n, 0 ≤ h n ∧ h n ≤ 1 ∧ h n t = 1) →
      ∃ b : ℕ, ∀ k ≥ b, P t (h b) (h k)) :
    ∃ (g : C(I, ℝ)) (f : ℕ → C(I, ℝ)) (t : ℕ → I),
      (∀ n, P (t n) g (f n)) ∧ ∀ s : Finset ℕ, ∑ i ∈ s, |f i| ≤ 1 := by
  obtain ⟨h, hc, ha, hb, hs⟩ := peakFamily
  choose b hstab using fun t => hP t (h t) (ha t) (hb t)
  obtain ⟨g, hg⟩ := infinitePeakFiber h hc b
  obtain ⟨t, r, ht, hr, hsep⟩ := separatedPoints _ hg
  choose m hm using fun i => hs (t i) (r i) (hr i)
  let k (i : ℕ) := max (m i) (b (t i))
  let f (i : ℕ) := h (t i) (k i)
  refine ⟨g, f, t, ?_, ?_⟩
  · intro i
    have hgi : h (t i) (b (t i)) = g := ht i
    rw [← hgi]
    exact hstab (t i) (k i) (le_max_right _ _)
  · refine sum_bound_of_separated f t r hsep ?_ ?_
    · exact fun i => ⟨(hb _ _).1, (hb _ _).2.1⟩
    · exact fun i => hm i (k i) (le_max_left _ _)

end BL.Q7
