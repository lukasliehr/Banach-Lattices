import Lean_Code.CM.Color.Charge

/-!
# Block exclusions with arbitrarily small exceptional mass

We use a sequence of colorings of the diffuse part whose pairwise
agreements have small mass. A finite disjointification then bounds the
exceptional indices for *any* comparison coloring, including one chosen
from the whole sequence by ultrafilters.
-/

open Filter Topology Set
open scoped Classical Cardinal
noncomputable section

namespace BL.CM.Color

variable {Q : Type}

private def FromBelow (μ : Charge Q) : Prop :=
  ∀ A : ℕ → Set Q, Monotone A → Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋃ i, A i)))

private lemma boundedInjection (code : Q ↪ (ℕ → ℕ)) :
    ∃ x : Q → ℝ, Function.Injective x ∧ ∀ a, x a ∈ Ioo (0 : ℝ) 1 := by
  have hc : #(ℕ → ℕ) = #(Ioo (0 : ℝ) 1) := by
    rw [Cardinal.mk_Ioo_real zero_lt_one, Cardinal.mk_arrow]
    simp [Cardinal.aleph0_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  exact ⟨fun a => (e (code a)).val,
    fun _ _ h => code.injective (e.injective (Subtype.ext h)), fun a => (e (code a)).property⟩

private def δ (n : ℕ) := (1/2 : ℝ)^n

private lemma δpos (n : ℕ) : 0 < δ n := by unfold δ; positivity

private lemma δanti : Antitone δ :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma δsmall {r : ℝ} (hr : 0 < r) : ∃ n, δ n < r := by
  have h : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (h.eventually (gt_mem_nhds hr)).exists

variable (μ : Charge Q)

private lemma subtract (A B : Set Q) (h : B ⊆ A) : μ (A \ B) = μ A - μ B := by
  have he := μ.add (A \ B) B disjoint_sdiff_left
  rw [sdiff_union_of_subset h] at he
  linarith

/-- Only finitely many points of substantial mass need separate treatment. -/
private theorem atoms (hμ : FromBelow μ) {η : ℝ} (hη : 0 < η) :
    ∃ H : Set Q, H.Finite ∧ μ ({a | 0 < μ {a}} \ H) < η := by
  let A (i : ℕ) := {a : Q | δ i ≤ μ {a}}
  have hm : Monotone A := fun _ _ hij _ ha => (δanti hij).trans ha
  have hu : (⋃ i, A i) = {a | 0 < μ {a}} := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      exact (δpos i).trans_le hi
    · intro ha
      obtain ⟨i, hi⟩ := δsmall ha
      exact mem_iUnion.mpr ⟨i, hi.le⟩
  have ht := hμ A hm
  obtain ⟨i, hi⟩ := (ht.eventually_const_lt (sub_lt_self _ hη)).exists
  rw [← hu]
  refine ⟨A i, μ.finite_many (δpos i) ?_, ?_⟩
  · intro s hs
    refine ⟨fun a => {a}, ?_, fun a ha => hs ha⟩
    exact fun _ _ _ _ h => disjoint_singleton.mpr h
  · rw [subtract μ _ _ (subset_iUnion A i)]
    linarith

private def cut (x : Q → ℝ) (A : Set Q) (t : ℝ) : Set Q := {a | a ∈ A ∧ x a ≤ t}

private lemma cut_mono (x : Q → ℝ) (A : Set Q) : Monotone (cut x A) :=
  fun _ _ h _ ha => ⟨ha.1, ha.2.trans h⟩

/-- The distribution of an injective real coordinate is continuous
on a set where all singletons have mass zero. -/
private lemma cut_continuous (hμ : FromBelow μ) (x : Q → ℝ) (hx : Function.Injective x)
    (A : Set Q) (ha : ∀ a ∈ A, μ {a} = 0) : Continuous (fun t => μ (cut x A t)) := by
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  let L (n : ℕ) := cut x A (t - δ n)
  let R (n : ℕ) := A \ cut x A (t + δ n)
  have hl : Monotone L := fun i j h => cut_mono x A (sub_le_sub_left (δanti h) _)
  have hr : Monotone R := fun i j h =>
    sdiff_subset_sdiff_right (cut_mono x A (add_le_add_right (δanti h) _))
  have hl' : (⋃ i, L i) = {a | a ∈ A ∧ x a < t} := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨hi.1, hi.2.trans_lt (sub_lt_self _ (δpos i))⟩
    · rintro ⟨h,h'⟩
      obtain ⟨i, hi⟩ := δsmall (sub_pos.mpr h')
      exact mem_iUnion.mpr ⟨i, h, by linarith⟩
  have hr' : (⋃ i, R i) = A \ cut x A t := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨hi.1, fun h' => hi.2 (cut_mono x A (le_add_of_nonneg_right (δpos i).le) h')⟩
    · rintro ⟨h,h'⟩
      have ht : t < x a := lt_of_not_ge (fun hle => h' ⟨h,hle⟩)
      obtain ⟨i, hi⟩ := δsmall (sub_pos.mpr ht)
      exact mem_iUnion.mpr ⟨i,h,fun hle => by linarith [hle.2]⟩
  have hz : μ (cut x A t) ≤ μ (⋃ i, L i) := by
    rw [hl']
    let C := {a | a ∈ A ∧ x a = t}
    have hs : C.Subsingleton := fun _ ha _ hb => hx (ha.2.trans hb.2.symm)
    have hC : μ C = 0 := by
      rcases hs.eq_empty_or_singleton with h|⟨a,h⟩
      · rw [h, μ.empty]
      have hmem : a ∈ C := by rw [h]; exact mem_singleton _
      rw [h, ha a hmem.1]
    have hsub : cut x A t ⊆ {a | a ∈ A ∧ x a < t} ∪ C := by
      rintro a ⟨ha, hat⟩
      exact hat.lt_or_eq.elim (fun h => Or.inl ⟨ha,h⟩) (fun h => Or.inr ⟨ha,h⟩)
    exact (μ.mono hsub).trans ((μ.union_le _ _).trans_eq (by rw [hC, add_zero]))
  have hRt := hμ R hr
  rw [hr', subtract μ _ _ (fun _ h => h.1)] at hRt
  obtain ⟨n, hn, hn'⟩ := (((hμ L hl).eventually_const_lt
    ((sub_lt_self _ hε).trans_le hz)).and
    (hRt.eventually_const_lt (sub_lt_self _ hε))).exists
  refine ⟨δ n, δpos n, fun t' ht => ?_⟩
  change μ (cut x A t) - ε < μ (cut x A (t - δ n)) at hn
  change μ A - μ (cut x A t) - ε < μ (A \ cut x A (t + δ n)) at hn'
  rw [subtract μ _ _ (fun _ h => h.1)] at hn'
  rw [Real.dist_eq, abs_lt] at ht ⊢
  have h1 := μ.mono (cut_mono x A (show t - δ n ≤ t' by linarith [ht.1]))
  have h2 := μ.mono (cut_mono x A (show t' ≤ t + δ n by linarith [ht.2]))
  constructor <;> linarith

private theorem splitMass (hμ : FromBelow μ) (code : Q ↪ (ℕ → ℕ))
    (A : Set Q) (ha : ∀ a ∈ A, μ {a} = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ μ A) :
    ∃ B ⊆ A, μ B = t := by
  obtain ⟨x, hx, h⟩ := boundedInjection code
  have he : cut x A 0 = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun a ha => (h a).1.not_ge ha.2
  have he' : cut x A 1 = A :=
    Subset.antisymm (fun _ ha => ha.1) (fun a ha => ⟨ha, (h a).2.le⟩)
  obtain ⟨u, hu⟩ := intermediate_value_univ (0 : ℝ) 1 (cut_continuous μ hμ x hx A ha)
    (show t ∈ Icc _ _ from ⟨by rw [he, μ.empty]; exact ht, by rwa [he']⟩)
  exact ⟨cut x A u, fun a h => h.1, hu⟩

private theorem colorCells (hμ : FromBelow μ) (code : Q ↪ (ℕ → ℕ))
    (A : Set Q) (ha : ∀ a ∈ A, μ {a} = 0) (k : ℕ) (hk : 0 < k) :
    ∃ f : Q → Fin k, ∀ i, μ {a | a ∈ A ∧ f a = i} ≤ μ A / k := by
  induction k generalizing A with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      refine ⟨fun _ => 0, fun i => ?_⟩
      rw [show (↑((0:ℕ)+1):ℝ) = 1 by norm_num, div_one]
      exact μ.mono fun _ h => h.1
    have hk' : 0 < k := Nat.pos_of_ne_zero h
    have hn : (1:ℝ) ≤ ↑(k+1) := by exact_mod_cast hk
    have hp : (0:ℝ) < k := by exact_mod_cast hk'
    obtain ⟨B,hB,hb⟩ := splitMass μ hμ code A ha (μ A / ↑(k+1))
      (div_nonneg (μ.nonneg _) (by linarith)) (div_le_self (μ.nonneg _) hn)
    obtain ⟨g,hg⟩ := ih (A \ B) (fun a h => ha a h.1) hk'
    refine ⟨fun a => if a ∈ B then 0 else (g a).succ, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · apply le_trans _ hb.le
      apply μ.mono
      rintro a ⟨_, he⟩
      by_contra hn
      simp only [if_neg hn] at he
      exact Fin.succ_ne_zero _ he
    · have hval : μ (A \ B) / ↑k = μ A / ↑(k+1) := by
        rw [subtract μ A B hB, hb, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      apply le_trans _ ((hg j).trans_eq hval)
      apply μ.mono
      rintro a ⟨hA, he⟩
      by_cases hm : a ∈ B
      · simp only [if_pos hm] at he
        exact (Fin.succ_ne_zero _ he.symm).elim
      · simp only [if_neg hm] at he
        exact ⟨⟨hA,hm⟩, Fin.succ_injective _ he⟩

/-- Split the cells of the joint profile of earlier colorings.
The next coloring has small agreement with each earlier one. -/
private theorem nextColor (hμ : FromBelow μ) (code : Q ↪ (ℕ → ℕ))
    (E : Set Q) (he : ∀ a ∈ E, μ {a} = 0) (k : ℕ) (hk : 0 < k)
    (n : ℕ) (u : Fin n → Q → Fin k) :
    ∃ g : Q → Fin k, ∀ i, μ {a | a ∈ E ∧ g a = u i a} ≤ μ E / k := by
  let profile (a : Q) : Fin n → Fin k := fun i => u i a
  let A (w : Fin n → Fin k) := {a | a ∈ E ∧ profile a = w}
  choose g hg using fun w => colorCells μ hμ code (A w) (fun a h => he a h.1) k hk
  let S : Finset (Fin n → Fin k) := Finset.univ
  have hd : (S : Set (Fin n → Fin k)).PairwiseDisjoint A := by
    intro w _ v _ h
    exact Set.disjoint_left.mpr fun _ hw hv => h (hw.2.symm.trans hv.2)
  have hu : (⋃ w ∈ S, A w) = E := by
    refine Subset.antisymm (iUnion_subset fun _ => iUnion_subset fun _ a h => h.1) ?_
    intro a ha
    exact mem_iUnion₂.mpr ⟨profile a, Finset.mem_univ _, ha, rfl⟩
  refine ⟨fun a => g (profile a) a, fun i => ?_⟩
  let B (w : Fin n → Fin k) := {a | a ∈ A w ∧ g w a = w i}
  have hs : {a | a ∈ E ∧ g (profile a) a = u i a} ⊆ ⋃ w ∈ S, B w := by
    rintro a ⟨ha,heq⟩
    exact mem_iUnion₂.mpr ⟨profile a, Finset.mem_univ _, ⟨ha,rfl⟩, heq⟩
  calc
    _ ≤ μ (⋃ w ∈ S, B w) := μ.mono hs
    _ ≤ ∑ w ∈ S, μ (B w) := μ.cover_le S B
    _ ≤ ∑ w ∈ S, μ (A w) / (k:ℝ) := Finset.sum_le_sum fun w _ => hg w (w i)
    _ = _ := by rw [← Finset.sum_div, ← μ.cover_eq S A hd, hu]

private theorem pairColors (hμ : FromBelow μ) (code : Q ↪ (ℕ → ℕ))
    (E : Set Q) (he : ∀ a ∈ E, μ {a} = 0) (k : ℕ) (hk : 0 < k) :
    ∃ g : ℕ → Q → Fin k,
      ∀ i j, i ≠ j → μ {a | a ∈ E ∧ g i a = g j a} ≤ μ E / k := by
  let step (n : ℕ) (u : ∀ i < n, Q → Fin k) : Q → Fin k :=
    (nextColor μ hμ code E he k hk n (fun i => u i i.isLt)).choose
  let g (n : ℕ) := Nat.strongRecOn (motive := fun _ => Q → Fin k) n step
  have h (i j : ℕ) (hji : j < i) : μ {a | a ∈ E ∧ g i a = g j a} ≤ μ E / k := by
    have hg : g i = step i (fun t _ => g t) := Nat.strongRecOn_eq step i
    rw [hg]
    exact (nextColor μ hμ code E he k hk i (fun x => g x)).choose_spec ⟨j,hji⟩
  refine ⟨g, fun i j hij => ?_⟩
  rcases hij.lt_or_gt with hlt | hgt
  · simpa only [eq_comm] using h j i hlt
  · exact h i j hgt

/-- Pairwise overlaps cost at most N times the common bound when each
of N sets is trimmed away from all the others. -/
private lemma fewLarge (A : ℕ → Set Q) (N : ℕ) {η τ : ℝ} (hτ : 0 ≤ τ)
    (hN : μ univ < N * (η/2)) (hsmall : (N:ℝ) * τ ≤ η/2)
    (hpair : ∀ i j, i ≠ j → μ (A i ∩ A j) ≤ τ) :
    ∀ᶠ i in atTop, μ (A i) < η := by
  let bad := {i : ℕ | η ≤ μ (A i)}
  have hf : bad.Finite := by
    by_contra hinf
    obtain ⟨s,hs,hh⟩ := Set.Infinite.exists_subset_card_eq hinf N
    let B (i : ℕ) := A i \ ⋃ j ∈ s.erase i, A i ∩ A j
    have hd : (s : Set ℕ).PairwiseDisjoint B := by
      intro i _ j hj hij
      exact disjoint_left.mpr fun _ hi hj' => hi.2 (mem_iUnion₂.mpr
        ⟨j, Finset.mem_erase.mpr ⟨hij.symm,hj⟩, hi.1,hj'.1⟩)
    have hl (i : ℕ) (hi : i ∈ s) : η/2 ≤ μ (B i) := by
      apply le_trans _ (μ.remove (A i) (⋃ j ∈ s.erase i, A i ∩ A j))
      have hu : μ (⋃ j ∈ s.erase i, A i ∩ A j) ≤ η/2 := by
        calc
          _ ≤ ∑ j ∈ s.erase i, μ (A i ∩ A j) := μ.cover_le (s.erase i) (fun j => A i ∩ A j)
          _ ≤ ∑ _j ∈ s.erase i, τ :=
            Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_erase.mp hj).1.symm
          _ ≤ ∑ _j ∈ s, τ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) (fun _ _ _ => hτ)
          _ ≤ _ := by rwa [Finset.sum_const, nsmul_eq_mul, hh]
      have hhi : η ≤ μ (A i) := hs hi
      linarith
    have hmass := (Finset.sum_le_sum hl).trans
      ((μ.cover_eq s B hd).symm.le.trans (μ.mono (subset_univ _)))
    rw [Finset.sum_const, nsmul_eq_mul, hh] at hmass
    exact hN.not_ge hmass
  obtain ⟨r, hr⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop r] with i hi
  exact lt_of_not_ge fun h => hi.not_ge (hr (show i ∈ bad from h))

private theorem balanced (hμ : FromBelow μ) (code : Q ↪ (ℕ → ℕ))
    (E : Set Q) (he : ∀ a ∈ E, μ {a} = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (g : ℕ → Q → Fin k),
      ∀ c : Q → Fin k, ∀ᶠ i in atTop, μ {a | a ∈ E ∧ g i a = c a} < η := by
  obtain ⟨N,hN⟩ := exists_nat_gt (μ univ / (η/2))
  obtain ⟨k,hk⟩ := exists_nat_gt ((N:ℝ) * μ E / (η/2))
  have hk' : (0:ℝ) < k :=
    (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (μ.nonneg E)) (half_pos hη).le).trans_lt hk
  obtain ⟨g,hg⟩ := pairColors μ hμ code E he k (by exact_mod_cast hk')
  refine ⟨k,g,fun c => ?_⟩
  apply fewLarge μ _ N (div_nonneg (μ.nonneg E) hk'.le) ((div_lt_iff₀ (half_pos hη)).mp hN)
  · rw [← mul_div_assoc, div_le_iff₀ hk']
    exact ((div_lt_iff₀' (half_pos hη)).mp hk).le
  · intro i j hij
    apply le_trans _ (hg i j hij)
    exact μ.mono fun a h => ⟨h.1.1, h.1.2.trans h.2.2.symm⟩

/-- The selected ultrafilter block color is allowed to depend on
the entire sequence of colorings. -/
theorem colors {Q : Type} (q : Q → Ultrafilter ℕ) (code : Q ↪ (ℕ → ℕ)) (p : Ultrafilter ℕ)
    (hne : ∀ a, q a ≠ p) (D : ℕ → Set ℕ) (hD : ∀ n : ℕ, ∃! i, n ∈ D i)
    (μ : Charge Q)
    (hμ : ∀ A : ℕ → Set Q, Monotone A → Tendsto (fun n => μ (A n)) atTop (nhds (μ (⋃ i, A i))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Q → Set ℕ) (W : Set ℕ) (G : ℕ → Set Q),
      (∀ a, B a ∉ q a) ∧ W ∈ p ∧ (∀ i a, a ∉ G i → D i ∩ W ⊆ B a) ∧
        ∀ᶠ i in atTop, μ (G i) < ε := by
  let P := {a : Q | 0 < μ {a}}
  obtain ⟨H,hH,hm⟩ := atoms μ hμ (half_pos hε)
  have he (a) (ha : a ∈ Pᶜ) : μ {a} = 0 := le_antisymm (le_of_not_gt ha) (μ.nonneg _)
  obtain ⟨k,g,hg⟩ := balanced μ hμ code Pᶜ he (half_pos hε)
  have hs (a) : ∃ U : Set ℕ, U ∈ p ∧ U ∉ q a := by
    by_contra! h
    exact hne a (Ultrafilter.eq_of_le fun U hU => h U hU)
  choose U hu hu' using hs
  let W := ⋂ a ∈ H, U a
  have hw : W ∈ p := (Filter.biInter_mem (f := (p : Filter ℕ)) hH).mpr (fun a _ => hu a)
  choose index hd huniq using hD
  have htarget (a : Q) : ∃ j : Fin k, ∀ᶠ n in (q a : Filter ℕ), g (index n) a = j := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun n => ⟨_,rfl⟩
  choose c hc using htarget
  let B (a : Q) := if a ∈ H then U a else {n | g (index n) a ≠ c a}
  let G (i : ℕ) := (P \ H) ∪ {a | a ∈ Pᶜ ∧ g i a = c a}
  refine ⟨B,W,G,?_,hw,?_,?_⟩
  · intro a
    unfold B
    split_ifs with ha
    · exact hu' a
    intro hb
    have hh : ∀ᶠ n in (q a : Filter ℕ), g (index n) a ≠ c a := hb
    obtain ⟨_, hh', hh''⟩ := ((hc a).and hh).exists
    exact hh'' hh'
  · rintro i a ha n ⟨hn,hW⟩
    unfold B
    split_ifs with h
    · exact mem_iInter₂.mp hW a h
    have h' : a ∈ Pᶜ := fun hP => ha (Or.inl ⟨hP,h⟩)
    have hi : index n = i := (huniq n i hn).symm
    exact fun hco => ha (Or.inr ⟨h', by rwa [hi] at hco⟩)
  · filter_upwards [hg c] with i hi
    have hmm : μ (P \ H) < ε/2 := hm
    exact (μ.union_le _ _).trans_lt ((add_lt_add hmm hi).trans_eq (add_halves ε))

end BL.CM.Color
