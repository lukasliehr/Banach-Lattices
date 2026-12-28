import Mathlib

/-!
For a bounded finitely additive set function with values in continuous functions
on a compact first countable space, the values on singletons tend to zero in
norm. We apply this diagonal estimate to order suprema of partial sums.
-/

open Filter Set Topology

namespace BL.Q7

/-- Two disjoint infinite subfamilies can be kept inside an infinite set. -/
private lemma splitInfinite {s : Set ℕ} (hs : s.Infinite) :
    ∃ a b : Set ℕ, a ⊆ s ∧ b ⊆ s ∧ a.Infinite ∧ b.Infinite ∧ Disjoint a b := by
  let := hs.to_subtype
  let e := Infinite.natEmbedding s
  let f : ℕ → ℕ := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨range (fun i => f (2 * i)), range (fun i => f (2 * i + 1)), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (e _).property
  · rintro _ ⟨i, rfl⟩
    exact (e _).property
  · apply infinite_range_of_injective
    intro i j h
    have := hf h
    omega
  · apply infinite_range_of_injective
    intro i j h
    have := hf h
    omega
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have := hf h
    omega

/-- Uniform smallness on *all* subsets of one infinite subpool. Only finite
additivity is used, including for subsets of an infinite remainder. -/
private lemma thin (f : Set ℕ → ℝ)
    (hadd : ∀ a b, Disjoint a b → f (a ∪ b) = f a + f b)
    (M : ℝ) (hb : ∀ a, |f a| ≤ M)
    {s : Set ℕ} (hs : s.Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set ℕ, t ⊆ s ∧ t.Infinite ∧ ∀ u ⊆ t, |f u| < ε := by
  by_contra! h
  have grow (k : ℕ) :
      ∃ p q r : Set ℕ, r ⊆ s ∧ r.Infinite ∧ Disjoint p r ∧ Disjoint q r ∧
        (k : ℝ) * ε ≤ f p - f q := by
    induction k with
    | zero => exact ⟨∅, ∅, s, Subset.rfl, hs, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨p, q, r, hr, hri, hp, hq, hk⟩ := ih
      obtain ⟨a, b, ha, hb', hai, hbi, hd⟩ := splitInfinite hri
      obtain ⟨u, hu, hlu⟩ := h a (ha.trans hr) hai
      have hub : Disjoint u b := hd.mono_left hu
      have hpb := hp.mono_right hb'
      have hqb := hq.mono_right hb'
      rcases le_abs.mp hlu with hpos | hneg
      · refine ⟨p ∪ u, q, b, hb'.trans hr, hbi, disjoint_union_left.mpr ⟨hpb, hub⟩, hqb, ?_⟩
        rw [hadd p u (hp.mono_right (hu.trans ha)), Nat.cast_succ]
        linarith
      · refine ⟨p, q ∪ u, b, hb'.trans hr, hbi, hpb, disjoint_union_left.mpr ⟨hqb, hub⟩, ?_⟩
        rw [hadd q u (hq.mono_right (hu.trans ha)), Nat.cast_succ]
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M) / ε)
  obtain ⟨p, q, _, _, _, _, _, hlarge⟩ := grow k
  linarith [(div_lt_iff₀ hε).mp hk, (abs_le.mp (hb p)).2, (abs_le.mp (hb q)).1]

/-- Every set between the two bounds is a candidate for the diagonal argument. -/
private structure Box (B : Set ℕ) where
  lo : Set ℕ
  hi : Set ℕ
  le : lo ⊆ hi
  sub : hi ⊆ B
  avail : (hi \ lo).Infinite

private lemma refineBox (f : ℕ → Set ℕ → ℝ)
    (hadd : ∀ j a b, Disjoint a b → f j (a ∪ b) = f j a + f j b)
    (M : ℝ) (hb : ∀ j a, |f j a| ≤ M)
    (hlim : ∀ a, Tendsto (fun j => f j a) atTop (𝓝 0))
    {B : Set ℕ} {ε : ℝ} (hε : 0 < ε) (hdiag : ∀ j ∈ B, ε ≤ |f j {j}|)
    (k : ℕ) (b : Box B) :
    ∃ c : Box B, b.lo ⊆ c.lo ∧ c.hi ⊆ b.hi ∧
      ∃ j ≥ k, ∀ A : Set ℕ, c.lo ⊆ A → A ⊆ c.hi → ε / 2 ≤ |f j A| := by
  have hsmall : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlim b.lo).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε / 4 by simpa)))
  obtain ⟨j, hj, hj'⟩ := b.avail.exists_gt (max k N)
  have hp : |f j b.lo| < ε / 4 := hN j ((le_max_right k N).trans hj'.le)
  have hd := hdiag j (b.sub hj.1)
  have hjlo : Disjoint b.lo {j} := Set.disjoint_singleton_right.2 hj.2
  obtain ⟨t, ht, hti, htail⟩ :=
    thin (f j) (hadd j) M (hb j) (b.avail.sdiff (Set.finite_singleton j)) hsmall
  let p := b.lo ∪ {j}
  have hpt : Disjoint p t := by
    apply Set.disjoint_left.mpr
    intro i hi hu
    exact hi.elim (ht hu).1.2 (ht hu).2
  have hin : p ∪ t ⊆ b.hi := by
    refine union_subset (union_subset b.le (singleton_subset_iff.mpr hj.1)) ?_
    exact fun _ h => (ht h).1.1
  let c : Box B := ⟨p, p ∪ t, subset_union_left, hin.trans b.sub,
    hti.mono (fun _ hu => ⟨Or.inr hu, (Set.disjoint_left.mp hpt.symm hu)⟩)⟩
  refine ⟨c, subset_union_left, hin, j, (le_max_left k N).trans hj'.le, ?_⟩
  intro A hmin hmax
  change p ⊆ A at hmin
  change A ⊆ p ∪ t at hmax
  have hrem : A \ p ⊆ t := fun _ h => (hmax h.1).resolve_left h.2
  have hdecomp : f j A = f j b.lo + f j {j} + f j (A \ p) := by
    calc
      f j A = f j (p ∪ (A \ p)) := congrArg (f j) (Set.union_sdiff_cancel hmin).symm
      _ = f j p + f j (A \ p) := hadd _ _ _ disjoint_sdiff_right
      _ = _ := by rw [show f j p = _ from hadd j b.lo {j} hjlo]
  have hr := abs_lt.mp (htail _ hrem)
  rcases le_abs.mp hd with hpos | hneg
  · exact le_abs.mpr (Or.inl (by linarith [(abs_lt.mp hp).1, hr.1]))
  · exact le_abs.mpr (Or.inr (by linarith [(abs_lt.mp hp).2, hr.2]))

/-- The diagonal of bounded pointwise-null additive rows cannot have a positive
lower bound on an infinite set. The nested upper bounds control the entire future. -/
private lemma noLargeDiagonal (f : ℕ → Set ℕ → ℝ)
    (hadd : ∀ j a b, Disjoint a b → f j (a ∪ b) = f j a + f j b)
    (M : ℝ) (hb : ∀ j a, |f j a| ≤ M)
    (hlim : ∀ a, Tendsto (fun j => f j a) atTop (𝓝 0))
    {B : Set ℕ} (hB : B.Infinite) {ε : ℝ} (hε : 0 < ε)
    (hdiag : ∀ j ∈ B, ε ≤ |f j {j}|) : False := by
  choose step hstep using refineBox f hadd M hb hlim hε hdiag
  let init : Box B := ⟨∅, B, empty_subset B, Subset.rfl, by simpa using hB⟩
  let b : ℕ → Box B := Nat.rec init step
  have blo : Monotone (fun k => (b k).lo) :=
    monotone_nat_of_le_succ (fun k => (hstep k (b k)).1)
  have bhi : Antitone (fun k => (b k).hi) :=
    antitone_nat_of_succ_le (fun k => (hstep k (b k)).2.1)
  let A := ⋃ k, (b k).lo
  have lo (k) : (b k).lo ⊆ A := subset_iUnion (fun i => (b i).lo) k
  have hi (k) : A ⊆ (b k).hi := by
    refine iUnion_subset (fun i => ?_)
    rcases le_total i k with h | h
    · exact (blo h).trans (b k).le
    · exact (b i).le.trans (bhi h)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlim A).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε / 2 by simp; positivity)))
  obtain ⟨j, hj, hjA⟩ := (hstep N (b N)).2.2
  exact not_lt_of_ge (hjA A (lo (N + 1)) (hi (N + 1))) (hN j hj)

/-- The singleton values of a bounded finitely additive continuous-function-valued
set function converge uniformly to zero. -/
theorem diagonal {K : Type*} [TopologicalSpace K] [FirstCountableTopology K] [CompactSpace K]
    (μ : Set ℕ → C(K, ℝ))
    (hadd : ∀ a b, Disjoint a b → μ (a ∪ b) = μ a + μ b)
    (M : ℝ) (hb : ∀ a, ‖μ a‖ ≤ M) :
    Tendsto (fun n : ℕ => ‖μ {n}‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun n => ha.trans_le (norm_nonneg _)), ?_⟩
  intro ε hε
  by_contra ht
  obtain ⟨i, hi, hlarge⟩ := extraction_of_frequently_atTop (not_eventually.mp ht)
  have existsPoint (j : ℕ) : ∃ t : K, ε / 2 < |μ {i j} t| := by
    by_contra! h
    have hu : ‖μ {i j}‖ ≤ ε / 2 :=
      ((μ {i j}).norm_le (by positivity)).mpr fun t => by simpa [Real.norm_eq_abs] using h t
    exact hlarge j (by linarith)
  choose t ht using existsPoint
  obtain ⟨x, p, hp, hx⟩ := CompactSpace.tendsto_subseq t
  let u := i ∘ p
  let ν : Set ℕ → C(K, ℝ) := fun A => μ (u '' A)
  have ha (a b : Set ℕ) (hd : Disjoint a b) (y : K) :
      ν (a ∪ b) y = ν a y + ν b y := by
    have hu : Function.Injective u := hi.injective.comp hp.injective
    simp only [ν, Set.image_union, hadd _ _ (Set.disjoint_image_of_injective hu hd),
      ContinuousMap.add_apply]
  have hv (A : Set ℕ) (y : K) : |ν A y| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((ν A).norm_coe_le_norm y).trans (hb _)
  let f : ℕ → Set ℕ → ℝ := fun j A => ν A (t (p j)) - ν A x
  have hf (j : ℕ) (a b : Set ℕ) (hd : Disjoint a b) : f j (a ∪ b) = f j a + f j b := by
    simp only [f, ha a b hd]
    ring
  have hfB (j : ℕ) (A : Set ℕ) : |f j A| ≤ M + M :=
    (abs_sub _ _).trans (add_le_add (hv _ _) (hv _ _))
  have hf0 (A : Set ℕ) : Tendsto (fun j => f j A) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (((ν A).continuous.tendsto x).comp hx)
  have he : 0 < ε / 4 := by positivity
  obtain ⟨B, _, hB, hsmall⟩ := thin (fun A => ν A x)
    (fun a b hd => ha a b hd x) M (fun a => hv a x) infinite_univ he
  refine noLargeDiagonal f hf (M + M) hfB hf0 hB he ?_
  intro j hj
  have hsub : {j} ⊆ B := singleton_subset_iff.mpr hj
  have h1 : ε / 2 < |ν {j} (t (p j))| := by
    simpa [ν, u] using ht (p j)
  have h2 : |ν {j} x| < ε / 4 := hsmall _ hsub
  change ε / 4 ≤ |ν {j} (t (p j)) - ν {j} x|
  have h3 := abs_add_le (ν {j} (t (p j)) - ν {j} x) (ν {j} x)
  rw [sub_add_cancel] at h3
  linarith

section OrderSums

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

/-- For increasing sequences the diagonal is cofinal among all pairwise sums. -/
private lemma lubAdd {a b : ℕ → X} {x y : X}
    (ma : Monotone a) (mb : Monotone b)
    (ha : IsLUB (range a) x) (hb : IsLUB (range b) y) :
    IsLUB (range fun n => a n + b n) (x + y) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact add_le_add (ha.1 (mem_range_self n)) (hb.1 (mem_range_self n))
  · intro z hz
    apply (ha.add hb).2
    intro w hw
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_add.mp hw
    exact (add_le_add (ma (le_max_left i j)) (mb (le_max_right i j))).trans
      (hz (mem_range_self (max i j)))

/-- Increasing order-bounded partial sums give an additive set function whose
values lie in the same interval. -/
private lemma orderSum
    (hX : ∀ a : ℕ → X, Monotone a → BddAbove (range a) → ∃ x, IsLUB (range a) x)
    (u : ℕ → X) (hu : ∀ i, 0 ≤ u i) (w : X)
    (hw : ∀ n : ℕ, ∑ i ∈ Finset.range n, u i ≤ w) :
    ∃ D : Set ℕ → X, (∀ a b, Disjoint a b → D (a ∪ b) = D a + D b) ∧
      (∀ a, 0 ≤ D a ∧ D a ≤ w) ∧ ∀ i, D {i} = u i := by
  classical
  let F (a : Set ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, a.indicator u i
  have hmono (a) : Monotone (F a) := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    simp only [F, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun i _ => hu i) n)
  have hub (a) : w ∈ upperBounds (range (F a)) := by
    rintro _ ⟨n, rfl⟩
    exact (Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => hu j) i)).trans (hw n)
  choose D hD using fun a => hX (F a) (hmono a) ⟨w, hub a⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro a b hd
    have e : F (a ∪ b) = fun n => F a n + F b n := by
      funext n
      simp only [F, Set.indicator_union_of_disjoint hd, Finset.sum_add_distrib]
    apply (hD _).unique
    rw [e]
    exact lubAdd (hmono a) (hmono b) (hD a) (hD b)
  · intro a
    refine ⟨?_, (hD a).2 (hub a)⟩
    simpa [F] using (hD a).1 (mem_range_self 0)
  · intro i
    have hsingle (m : ℕ) (hm : i < m) : F {i} m = u i := by
      dsimp [F]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact Set.indicator_of_notMem (by simpa using hji) _
      · simp [hm]
    apply (hD _).unique
    apply IsGreatest.isLUB
    refine ⟨⟨i+1, hsingle (i+1) (by omega)⟩, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (hmono {i} (le_max_left m (i+1))).trans_eq (hsingle (max m (i+1)) (by omega))

end OrderSums

private lemma exhaustNonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (hX : ∀ a : ℕ → X, Monotone a → BddAbove (range a) → ∃ x, IsLUB (range a) x)
    (R : X →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℕ → X) (hu : ∀ i, 0 ≤ u i)
    (w : X) (hw : ∀ n : ℕ, ∑ i ∈ Finset.range n, u i ≤ w) :
    Tendsto (fun n => R (u n)) atTop (𝓝 0) := by
  obtain ⟨D, ha, hb, hs⟩ := orderSum hX u hu w hw
  have hb' (a) : ‖R (D a)‖ ≤ ‖R‖ * ‖w‖ := by
    apply (R.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (hb a).1]
    exact (hb a).2.trans (le_abs_self _)
  have h := diagonal (fun a => R (D a))
    (fun a b hd => by rw [ha a b hd, map_add]) _ hb'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [hs] using h

/-- Exhaustion for an order-summable sequence, with no positivity assumption on
the map or the individual terms. -/
theorem exhaust {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (hX : ∀ a : ℕ → X, Monotone a → BddAbove (Set.range a) → ∃ x, IsLUB (Set.range a) x)
    (R : X →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) (v : ℕ → X) (w : X)
    (hw : ∀ n : ℕ, ∑ i ∈ Finset.range n, |v i| ≤ w) :
    Filter.Tendsto (fun n => ‖R (v n)‖) Filter.atTop (nhds 0) := by
  have h₁ := exhaustNonneg hX R (fun i => |v i|) (fun i => abs_nonneg _) w hw
  have h₂ := exhaustNonneg hX R (fun i => |v i| + v i)
    (fun i => neg_le_iff_add_nonneg.mp (neg_le_abs _)) (w + w) (by
      intro n
      rw [Finset.sum_add_distrib]
      exact add_le_add (hw n) ((Finset.sum_le_sum (fun i _ => le_abs_self _)).trans (hw n)))
  simpa only [map_add, add_sub_cancel_left, sub_zero, norm_zero] using (h₂.sub h₁).norm

end BL.Q7
