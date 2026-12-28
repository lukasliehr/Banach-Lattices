import Lean_Code.Free.Tree.Blocks

/-! # The two kinds of branch selection -/

open Finset Classical
open scoped ENNReal
noncomputable section

namespace BL.F1
namespace Tree

def Signed (g : ℕ → Branch) (v : Block) : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℝ), (∀ i, |e i| ≤ 1) →
    ‖∑ i ∈ s, e i • J (g i) v‖ ≤ 2 * ‖v‖

/-- Quantitative version for arbitrary bounded vectors in the selected blocks. -/
def SignedFamily (g : ℕ → Branch) (v : ℕ → Block) : Prop :=
  ∀ C : ℝ, (∀ i, ‖v i‖ ≤ C) → ∀ (s : Finset ℕ) (e : ℕ → ℝ), (∀ i, |e i| ≤ 1) →
    ‖∑ i ∈ s, e i • J (g i) (v i)‖ ≤ 3 / 2 * C

theorem SignedFamily.constant {g : ℕ → Branch} {v : Block}
    (h : SignedFamily g (fun _ => v)) : Signed g v := by
  intro s e he
  exact (h ‖v‖ (fun _ => le_rfl) s e he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

/-- A common numerical estimate for each coordinate of a signed sum. -/
private lemma norm_sparse {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (e : ι → ℝ) (he : ∀ i, |e i| ≤ 1) (f : ι → Block)
    (zero : ∀ i, ¬ P i → f i = 0)
    (b : ℝ) (bound : ∀ i, ‖f i‖ ≤ b) :
    ‖∑ i ∈ s, e i • f i‖ ≤ ((s.filter P).card : ℝ) * b := by
  rw [← sum_subset (filter_subset P s) (by
    intro i hi hnot
    have hn : ¬ P i := fun h => hnot (mem_filter.mpr ⟨hi,h⟩)
    rw [zero i hn, smul_zero])]
  calc
    _ ≤ ∑ _i ∈ s.filter P, b := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (he i)).trans (bound _)
    _ = _ := by simp

/-- For each cut either all contributions vanish or at most k+1 branches
can contribute at level k. -/
theorem signed_of_count {g : ℕ → Branch} (hg : Function.Injective g) (v : ℕ → Block)
    (h : ∀ (c : Cut) (s : Finset ℕ), (∀ i, d c.k (v i) = 0) ∨
      (s.filter (fun i => g i ∈ c.s)).card ≤ c.k + 1) : SignedFamily g v := by
  intro C hC s e he
  have hC₀ := (norm_nonneg _).trans (hC 0)
  apply norm_le (by positivity)
  intro t
  rw [map_sum]
  simp only [map_smul, ev_J]
  cases t with
  | inl η =>
    have hc : (s.filter (fun i => g i = η)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      exact hg ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    refine (norm_sparse s (fun i => g i = η) e he (fun i => column (g i) (v i) (.inl η))
      (by intro i hi; simp [column, hi]) C ?_).trans ?_
    · intro i
      rw [column]
      split
      · exact hC _
      · simpa using hC₀
    · apply mul_le_mul_of_nonneg_right _ hC₀
      exact le_trans (b := (1 : ℝ)) (by exact_mod_cast hc) (by norm_num)
  | inr c =>
    rcases h c s with hv | hc
    · have hzero (i : ℕ) : column (g i) (v i) (.inr c) = 0 := by
        simp [column, hv]
      simp only [hzero, smul_zero, sum_const_zero, norm_zero]
      positivity
    have hbound (i : ℕ) :
        ‖column (g i) (v i) (.inr c)‖ ≤ (2 ^ c.k : ℝ)⁻¹ * (3 / 2 * C) :=
      (column_cut_bound _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC _) (by norm_num)) (by positivity))
    refine (norm_sparse s (fun i => g i ∈ c.s) e he (fun i => column (g i) (v i) (.inr c))
      (by intro i hi; simp [column, hi]) _ hbound).trans ?_
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast hc.trans (Nat.lt_two_pow_self (n := c.k))

/-- The selected sequence eventually uses just one child at each level. -/
private lemma signed_of_converging {g : ℕ → Branch} (hg : Function.Injective g)
    (h : ∀ k i j, k ≤ i → k ≤ j → g i k = g j k) : ∀ v, SignedFamily g v := by
  intro v
  apply signed_of_count hg
  intro c s
  right
  let u := s.filter (fun i => g i ∈ c.s)
  have he : (u.filter (fun i => i < c.k)).card ≤ c.k := by
    refine (card_le_card (t := range c.k) ?_).trans (card_range _).le
    exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have ht : (u.filter (fun i => ¬ i < c.k)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha', ha''⟩ := mem_filter.mp ha
    obtain ⟨hb', hb''⟩ := mem_filter.mp hb
    exact hg (c.sep _ (mem_filter.mp ha').2 _ (mem_filter.mp hb').2
      (h _ _ _ (le_of_not_gt ha'') (le_of_not_gt hb'')))
  change u.card ≤ _
  rw [← card_filter_add_card_filter_not (s := u) (fun i => i < c.k)]
  exact Nat.add_le_add he ht

/-- Branches in different children only meet a common cut once, except
at the splitting level itself. -/
private lemma signed_of_split {g : ℕ → Branch} {k : ℕ}
    (hsame : ∀ i j l, l < k → g i l = g j l)
    (hdiff : Function.Injective fun i => g i k) (v : ℕ → Block)
    (hv : ∀ i, d k (v i) = 0) : SignedFamily g v := by
  have hg : Function.Injective g := fun i j he => hdiff (congrFun he _)
  apply signed_of_count hg
  intro c s
  by_cases hk : c.k = k
  · exact Or.inl (hk.symm ▸ hv)
  right
  apply le_trans _ (Nat.succ_le_succ (Nat.zero_le _))
  apply card_le_one.mpr
  intro i hi j hj
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact hg (c.sep _ h₁ _ h₂ (hsame i j _ hlt))
  · exact hdiff (c.same _ h₁ _ h₂ _ hgt)


private def Common (s : Set Branch) (m : ℕ) : Prop :=
  ∀ γ ∈ s, ∀ η ∈ s, ∀ i < m, γ i = η i

private theorem next_family {s : Set Branch} {m : ℕ} (hi : s.Infinite)
    (hc : Common s m) (hf : ((fun γ : Branch => γ m) '' s).Finite) :
    ∃ t : Set Branch, t ⊆ s ∧ t.Infinite ∧ Common t (m + 1) := by
  let t (j : ℕ) := {γ ∈ s | γ m = j}
  obtain ⟨j, hj⟩ : ∃ j, (t j).Infinite := by
    by_contra! h
    apply hi
    apply (hf.biUnion (t := t) (fun j _ => h j)).subset
    exact fun γ hγ => Set.mem_iUnion₂.mpr ⟨γ m, ⟨γ, hγ, rfl⟩, hγ, rfl⟩
  refine ⟨t j, fun _ h => h.1, hj, ?_⟩
  intro γ hγ η hη i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact hc _ hγ.1 _ hη.1 _ hlt
  · exact hγ.2.trans hη.2.symm

private theorem select_converging {s : Set Branch} {m : ℕ} (hi : s.Infinite)
    (hc : Common s m) (hf : ∀ (k : ℕ), m ≤ k → ∀ t : Set Branch, t ⊆ s → Common t k →
      ((fun γ : Branch => γ k) '' t).Finite) :
    ∃ g : ℕ → Branch, Function.Injective g ∧ (∀ i, g i ∈ s) ∧
      ∀ k i j, k ≤ i → k ≤ j → g i k = g j k := by
  let State (n : ℕ) := {t : Set Branch // t ⊆ s ∧ t.Infinite ∧ Common t (m + n)}
  let pick (n : ℕ) (q : State n) := q.property.2.1.nonempty.choose
  have hpick (n : ℕ) (q : State n) : pick n q ∈ q.val :=
    q.property.2.1.nonempty.choose_spec
  have step (n : ℕ) (q : State n) :
      ∃ r : State (n+1), r.val ⊆ q.val ∧ pick n q ∉ r.val := by
    obtain ⟨t, hsub, hit, hct⟩ := next_family q.property.2.1 q.property.2.2
      (hf (m+n) (by omega) _ q.property.1 q.property.2.2)
    let u := t \ {pick n q}
    have hut : u ⊆ t := Set.sdiff_subset
    have hu : u.Infinite := hit.sdiff (Set.finite_singleton _)
    have hcu : Common u (m + (n+1)) :=
      fun γ hγ η hη => hct γ (hut hγ) η (hut hη)
    exact ⟨⟨u, hut.trans (hsub.trans q.property.1), hu, hcu⟩, hut.trans hsub,
      fun h => h.2 rfl⟩
  choose next hnext using step
  let q : ∀ n : ℕ, State n := Nat.rec (motive := State) ⟨s, Set.Subset.rfl, hi, hc⟩ next
  have hanti : Antitone (fun n => (q n).val) :=
    antitone_nat_of_succ_le fun n => (hnext n (q n)).1
  let g (i : ℕ) := pick (i+1) (q (i+1))
  have hg (i : ℕ) : g i ∈ (q (i+1)).val := hpick _ _
  have hdiff {i j : ℕ} (h : i < j) : g i ≠ g j := by
    intro he
    have hmiss : g i ∉ (q (i+2)).val := (hnext (i+1) (q (i+1))).2
    exact hmiss (he ▸ hanti (show i + 2 ≤ j + 1 by omega) (hg j))
  refine ⟨g, ?_, fun i => (q (i+1)).property.1 (hg i), ?_⟩
  · intro i j he
    exact (lt_trichotomy i j).resolve_left (fun h => hdiff h he) |>.resolve_right
      (fun h => hdiff h he.symm)
  · intro k i j hki hkj
    exact (q (k+1)).property.2.2 _ (hanti (Nat.succ_le_succ hki) (hg i))
      _ (hanti (Nat.succ_le_succ hkj) (hg j)) k (by omega)

end Tree

open BL.F1.Tree

/-- An infinite family with a common prefix either admits uniformly bounded
signed sums, or admits them for vectors in the kernel at one later level. -/
theorem branchSelection_bounded (m : ℕ) (s : Set Branch) (hi : s.Infinite)
    (hc : ∀ γ ∈ s, ∀ η ∈ s, ∀ i < m, γ i = η i) :
    ∃ g : ℕ → Branch, Function.Injective g ∧ (∀ i, g i ∈ s) ∧
      ((∀ v, SignedFamily g v) ∨
        ∃ k ≥ m, ∀ v : ℕ → Block, (∀ i, d k (v i) = 0) → SignedFamily g v) := by
  by_cases hf : ∀ (k : ℕ), m ≤ k → ∀ t : Set Branch, t ⊆ s → Common t k →
      ((fun γ : Branch => γ k) '' t).Finite
  · obtain ⟨g, hg, hgs, hgk⟩ := select_converging hi hc hf
    exact ⟨g, hg, hgs, Or.inl (signed_of_converging hg hgk)⟩
  push Not at hf
  obtain ⟨k, hk, t, ht, hct, hinf⟩ := hf
  let u := (fun γ : Branch => γ k) '' t
  let a := hinf.natEmbedding u
  choose g hgt hga using (fun j => (a j).property)
  have he : Function.Injective (fun i => g i k) := by
    intro i j hij
    apply a.injective
    exact Subtype.ext ((hga i).symm.trans (hij.trans (hga j)))
  refine ⟨g, fun i j heq => he (congrFun heq k), fun i => ht (hgt i), Or.inr ⟨k, hk, ?_⟩⟩
  exact signed_of_split (fun i j => hct _ (hgt i) _ (hgt j)) he

/-- The fixed-vector form used by the positive generators. -/
theorem branchSelection (m : ℕ) (s : Set Branch) (hi : s.Infinite)
    (hc : ∀ γ ∈ s, ∀ η ∈ s, ∀ i < m, γ i = η i) :
    ∃ g : ℕ → Branch, Function.Injective g ∧ (∀ i, g i ∈ s) ∧
      ((∀ v, Signed g v) ∨ ∃ k ≥ m, ∀ v, d k v = 0 → Signed g v) := by
  obtain ⟨g, hg, hgs, h⟩ := branchSelection_bounded m s hi hc
  refine ⟨g, hg, hgs, ?_⟩
  rcases h with h | ⟨k, hk, h⟩
  · exact Or.inl (fun v => (h (fun _ => v)).constant)
  · exact Or.inr ⟨k, hk, fun v hv => (h (fun _ => v) (fun _ => hv)).constant⟩

end BL.F1
end
