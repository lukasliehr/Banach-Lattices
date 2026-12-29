import Lean_Code.CM.Obstruction.Exhaust
/-! An increasing sequence of legal tests with two controlled exceptional bands. -/
open Filter Topology Set Classical
noncomputable section

namespace BL.CM.Probe
variable {m : ℕ} {P : Row m →L[ℝ] Row 0}

def η : ℝ := 1/50
theorem η_pos : 0 < η := by norm_num [η]

def whole (A : ℕ → Set ℕ) := ⋃ i, A i

def exceptional (A : ℕ → Set ℕ) : Set Off :=
  {a | whole A ∈ (point (some a)).val ∧ ∀ i, A i ∉ (point (some a)).val}

structure Chosen (P : Row m →L[ℝ] Row 0) where
  b : Labels
  hb : Valid b
  A : ℕ → Set ℕ
  hd : Pairwise (fun i j => Disjoint (A i) (A j))
  t : ℕ → FinPt
  ht : Pairwise (fun i j => Disjoint (t i).2 (t j).2)
  R : ℕ → Set Off
  G : ℕ → Set Off
  later : ∀ a, ∀ᶠ n in atTop, a ∉ R n
  cover : ∀ n a, a ∉ G n → A n ⊆ b a
  big : ∀ n, 3/4 < |ν P (t n) (test m hb (A n))|
  small : ∀ n, ρ P (t n) (G n \ R n) < η

structure Packet (P : Row m →L[ℝ] Row 0) extends Chosen P where
  avoid : whole A ∉ base.val
  cheap : ∀ n, ρ P (t n) (exceptional A) < η

theorem choose_tests (b : Labels) (W : Set ℕ) (R G : ℕ → Set Off) (hb : Valid b)
    (hlate : ∀ a, ∀ᶠ n in atTop, a ∉ R n)
    (hc : ∀ i a, a ∉ G i → block i ∩ W ⊆ b a)
    (hp : ∀ (n : ℕ) (F : Finset (Set ℕ)) (h : ℕ), ∃ i ≥ h, ∃ t,
      Disjoint t.2 F ∧ Legal P b W i t ∧ ρ P t (G i \ R n) < η) :
    Nonempty (Chosen P) := by
  choose i hi t ht hl hs using hp
  let loop : ℕ → ℕ × Finset (Set ℕ) := Nat.rec (motive := fun _ => ℕ × Finset (Set ℕ))
    (0,∅) fun n x => (i n x.2 x.1 + 1, x.2 ∪ (t n x.2 x.1).2)
  let j n := i n (loop n).2 (loop n).1
  let v n := t n (loop n).2 (loop n).1
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun n => hi _ (loop (n+1)).2 (loop (n+1)).1
  have hL : Monotone (fun n => (loop n).2) := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  have hv (n k : ℕ) (h : n < k) : Disjoint (v n).2 (v k).2 := by
    have hu : (v n).2 ⊆ (loop (n+1)).2 := Finset.subset_union_right
    exact (ht k (loop k).2 (loop k).1).symm.mono_left (hu.trans (hL h))
  have hl' (n : ℕ) : ∃ A, A ⊆ block (j n) ∩ W ∧
      3/4 < |ν P (v n) (test m hb A)| := by
    obtain ⟨_,A,hA,_,hg⟩ := hl n (loop n).2 (loop n).1
    exact ⟨A,hA,hg⟩
  choose A hA hg using hl'
  refine ⟨⟨b,hb,A,?_,v,?_,R,G ∘ j,hlate,?_,hg,fun n => hs _ _ _⟩⟩
  · intro l k h
    exact (block_disjoint (hj.injective.ne h)).mono
      ((hA l).trans inter_subset_left) ((hA k).trans inter_subset_left)
  · intro l k h
    rcases lt_or_gt_of_ne h with h|h
    · exact hv _ _ h
    · exact (hv _ _ h).symm
  · exact fun n a ha => (hA n).trans (hc (j n) a ha)

private theorem faces (s : Chosen P) :
    Pairwise (fun i j => Disjoint (whole (s.A ∘ Nat.pair i)) (whole (s.A ∘ Nat.pair j))) := by
  intro i j h
  refine Set.disjoint_left.mpr ?_
  intro n hn hj
  obtain ⟨u,hu⟩ := mem_iUnion.mp hn
  obtain ⟨v,hv⟩ := mem_iUnion.mp hj
  have hne : Nat.pair i u ≠ Nat.pair j v := by
    intro he
    have he' := congrArg (fun l => (Nat.unpair l).1) he
    exact h (by simpa using he')
  exact Set.disjoint_left.mp (s.hd hne) hu hv

private theorem apart (s : Chosen P) :
    Pairwise (fun i j => Disjoint (exceptional (s.A ∘ Nat.pair i)) (exceptional (s.A ∘ Nat.pair j))) := by
  intro i j h
  refine Set.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨_,hn,hk⟩ := Ultrafilter.nonempty_of_mem
    (show whole (s.A ∘ Nat.pair i) ∩ whole (s.A ∘ Nat.pair j) ∈ (point (some a)).val from
      inter_mem ha.1 hb.1)
  exact Set.disjoint_left.mp (faces s h) hn hk

theorem packet (s : Chosen P) : Nonempty (Packet P) := by
  have hp : ∀ᶠ i in atTop, whole (s.A ∘ Nat.pair i) ∉ base.val := by
    by_cases h : ∃ k, whole (s.A ∘ Nat.pair k) ∈ base.val
    · obtain ⟨k,hk⟩ := h
      filter_upwards [eventually_gt_atTop k] with i hi
      intro he
      obtain ⟨_,h1,h2⟩ := Ultrafilter.nonempty_of_mem
        (show whole (s.A ∘ Nat.pair k) ∩ whole (s.A ∘ Nat.pair i) ∈ base.val from inter_mem hk he)
      exact Set.disjoint_left.mp (faces s hi.ne) h1 h2
    · push Not at h
      exact Filter.Eventually.of_forall h
  have hx : ∃ i, whole (s.A ∘ Nat.pair i) ∉ base.val ∧
      ∀ n, ρ P (s.t (Nat.pair i n)) (exceptional (s.A ∘ Nat.pair i)) < η := by
    by_contra! h
    have pick (i : ℕ) : ∃ n, whole (s.A ∘ Nat.pair i) ∉ base.val →
        η ≤ ρ P (s.t (Nat.pair i n)) (exceptional (s.A ∘ Nat.pair i)) := by
      by_cases he : whole (s.A ∘ Nat.pair i) ∉ base.val
      · obtain ⟨n,hn⟩ := h i he
        exact ⟨n,fun _ => hn⟩
      · exact ⟨0,fun h => False.elim (he h)⟩
    choose n hn using pick
    let t (i : ℕ) := s.t (Nat.pair i (n i))
    have ht : Pairwise (fun i j => Disjoint (t i).2 (t j).2) := by
      intro i j hij
      apply s.ht
      intro he
      have he' := congrArg (fun l => (Nat.unpair l).1) he
      exact hij (by simpa using he')
    obtain ⟨i,hi,hu⟩ := (hp.and ((exhaust P t _ ht (apart s)).eventually_lt_const η_pos)).exists
    exact hu.not_ge (hn i hi)
  obtain ⟨i,hi,hb⟩ := hx
  let r := Nat.pair i
  have hr : StrictMono r := fun _ _ h => Nat.pair_lt_pair_right _ h
  exact ⟨⟨⟨s.b,s.hb,s.A ∘ r,fun _ _ h => s.hd (hr.injective.ne h),
    s.t ∘ r,fun _ _ h => s.ht (hr.injective.ne h),s.R ∘ r,s.G ∘ r,
    fun a => hr.tendsto_atTop.eventually (s.later a),fun n => s.cover (r n),
    fun n => s.big (r n),fun n => s.small (r n)⟩,hi,hb⟩⟩

end BL.CM.Probe
