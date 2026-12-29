import Lean_Code.CM.Color.Charge

/-!
# Uniform control away from finite sets of labels

Select the actual tests from the outset. Two rounds of disjointification
use only finite unions, including when a charge is purely finitely additive.
-/
open Filter Topology Set
open scoped Classical
noncomputable section
namespace BL.CM.Color

variable {Q T L : Type}

def part (A : ℕ → Set Q) (i m : ℕ) := A i \ ⋃ j ∈ Finset.Ioc i m, A j

theorem part_disjoint (A : ℕ → Set Q) (s : Finset ℕ) {m : ℕ} (hm : ∀ i ∈ s, i ≤ m) :
    (s : Set ℕ).PairwiseDisjoint (fun i => part A i m) := by
  have hh {i j : ℕ} (h : i < j) (hj : j ∈ s) : Disjoint (part A i m) (part A j m) := by
    refine disjoint_left.mpr fun x hi hx => hi.2 ?_
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_Ioc.mpr ⟨h,hm _ hj⟩,hx.1⟩
  intro i hi j hj hij
  rcases hij.lt_or_gt with he|he
  · exact hh he hj
  · exact (hh he hi).symm

abbrev freeN : Filter ℕ := hyperfilter ℕ

theorem free_ge (n : ℕ) : ∀ᶠ i in freeN, n < i :=
  (eventually_gt_atTop n).filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem part_small (A : ℕ → Set Q) (ρ : ℕ → Charge Q) {M : ℝ} (hb : ∀ n, ρ n univ ≤ M)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in freeN, ∃ m, ∀ᶠ j in freeN, ρ j (part A i m) < c := by
  apply Eventually.filter_mono hyperfilter_le_cofinite
  rw [eventually_cofinite]
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (M / c)
  obtain ⟨s,hs,hh⟩ := Set.Infinite.exists_subset_card_eq hinf n
  let m := s.sup id
  have hd := part_disjoint A s (m := m) (fun _ hi => Finset.le_sup (f := id) hi)
  have he : ∀ᶠ j in freeN, ∀ i ∈ s, c ≤ ρ j (part A i m) := by
    refine (s.eventually_all).mpr fun i hi => ?_
    have h' : ¬ ∀ᶠ j in freeN, ρ j (part A i m) < c := fun h => (hs hi) ⟨m,h⟩
    exact Ultrafilter.frequently_iff_eventually.mp
      (show ∃ᶠ j in freeN, c ≤ ρ j (part A i m) from fun h =>
        h' (h.mono fun _ h => lt_of_not_ge h))
  obtain ⟨j,hj⟩ := he.exists
  have hl : (n : ℝ)*c ≤ M := by
    rw [← hh,← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum hj).trans ?_
    rw [← (ρ j).cover_eq _ _ hd]
    exact ((ρ j).mono (subset_univ _)).trans (hb j)
  exact (not_le_of_gt ((div_lt_iff₀ hc).mp hn)) hl


theorem select_parts (A : ℕ → Set Q) (ρ : ℕ → Charge Q) {M : ℝ} (hb : ∀ n, ρ n univ ≤ M)
    {c : ℝ} (hc : 0 < c) :
    ∃ (v m : ℕ → ℕ), StrictMono v ∧
      ∀ n, ρ (v n) (⋃ i ∈ Finset.range n, part A (v i) (m i)) ≤ c := by
  obtain ⟨δ,hδ,ht⟩ := budget hc
  let P (x : ℕ × ℕ × ℕ) := ∀ᶠ j in freeN, ρ j (part A x.2.1 x.2.2) < δ x.1
  let R (x y : ℕ × ℕ × ℕ) := x.1 < y.1 ∧ x.2.1 < y.2.1 ∧ ρ y.2.1 (part A x.2.1 x.2.2) < δ x.1
  have step (s : Finset (ℕ × ℕ × ℕ)) (hs : ∀ x ∈ s, P x) : ∃ y, P y ∧ ∀ x ∈ s, R x y := by
    let k := s.sup Prod.fst + 1
    have hh : ∀ᶠ j in freeN, ∀ x ∈ s, x.2.1 < j ∧ ρ j (part A x.2.1 x.2.2) < δ x.1 :=
      (s.eventually_all).mpr fun x hx => (free_ge x.2.1).and (hs x hx)
    obtain ⟨j,⟨m,hm⟩,hj⟩ := ((part_small A ρ hb (hδ k)).and hh).exists
    exact ⟨(k,j,m),hm, fun x hx => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx),hj x hx⟩⟩
  obtain ⟨f,_,hf⟩ := exists_seq_of_forall_finset_exists P R step
  have hk : StrictMono (fun n => (f n).1) := fun i j h => (hf i j h).1
  refine ⟨fun n => (f n).2.1,fun n => (f n).2.2,fun i j h => (hf i j h).2.1,fun n => ?_⟩
  exact ((ρ _).cover_le ..).trans ((Finset.sum_le_sum fun i hi =>
    (hf i n (Finset.mem_range.mp hi)).2.2.le).trans (budget_subseq ht hk _))

def Exhausts (s : T → Finset L) (ρ : T → Charge Q) : Prop :=
  ∀ (t : ℕ → T) (A : ℕ → Set Q), Pairwise (fun i j => Disjoint (s (t i)) (s (t j))) →
    Pairwise (fun i j => Disjoint (A i) (A j)) →
    Tendsto (fun n => ρ (t n) (A n)) atTop (𝓝 0)

theorem disjoint_seq {α : Type} [PartialOrder α] [OrderBot α] {f : ℕ → α}
    (h : ∀ i j, i < j → Disjoint (f i) (f j)) : Pairwise (fun i j => Disjoint (f i) (f j)) :=
  fun i j hij => hij.lt_or_gt.elim (h i j) (fun he => (h j i he).symm)


theorem control (s : T → Finset L) (ρ : T → Charge Q) {M : ℝ} (hb : ∀ t, ρ t univ ≤ M)
    (hex : Exhausts s ρ) {d : ℝ} (hd : 0 < d) :
    ∃ (ν : Charge Q) (a : ℝ), 0 < a ∧ ∀ B, ν B < a →
      ∃ F, ∀ t, Disjoint (s t) F → ρ t B < d := by
  by_contra! h
  obtain ⟨δ,hδ,ht⟩ := budget (show 0 < d/4 by positivity)
  let P (x : ℕ × T × Set Q) := d ≤ ρ x.2.1 x.2.2
  let R (x y : ℕ × T × Set Q) :=
    x.1 < y.1 ∧ Disjoint (s x.2.1) (s y.2.1) ∧ ρ x.2.1 y.2.2 < δ y.1
  have step (u : Finset (ℕ × T × Set Q)) (_ : ∀ x ∈ u, P x) : ∃ y, P y ∧ ∀ x ∈ u, R x y := by
    let k := u.sup Prod.fst + 1
    obtain ⟨B,hB,hF⟩ := h (Charge.total u fun x => ρ x.2.1) (δ k) (hδ k)
    obtain ⟨t,hs,hh⟩ := hF (u.biUnion fun x => s x.2.1)
    refine ⟨(k,t,B),hh,fun x hx => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx),?_,?_⟩⟩
    · exact hs.symm.mono_left (Finset.subset_biUnion_of_mem (fun x => s x.2.1) hx)
    · exact (Finset.single_le_sum (f := fun x => ρ x.2.1 B)
        (fun _ _ => Charge.nonneg ..) hx).trans_lt hB
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists P R step
  let A (i : ℕ) := (f i).2.2
  let t (i : ℕ) := (f i).2.1
  have hk : StrictMono (fun n => (f n).1) := fun i j h => (hr i j h).1
  have hl (i m) : 3*d/4 ≤ ρ (t i) (part A i m) := by
    have hu : ρ (t i) (⋃ j ∈ Finset.Ioc i m, A j) ≤ d/4 :=
      ((ρ _).cover_le ..).trans ((Finset.sum_le_sum fun j hj =>
        (hr i j (Finset.mem_Ioc.mp hj).1).2.2.le).trans (budget_subseq ht hk _))
    apply le_trans _ ((ρ _).remove ..)
    have hi : d ≤ ρ (t i) (A i) := hf i
    linarith
  obtain ⟨v,m,hv,hm⟩ := select_parts A (fun i => ρ (t i)) (fun _ => hb _) (by positivity : 0 < d/4)
  let B (i : ℕ) := part A (v i) (m i)
  let C (i : ℕ) := B i \ ⋃ j ∈ Finset.range i, B j
  have hd' := hex (fun i => t (v i)) C
    (disjoint_seq (f := fun i => s (t (v i))) fun i j hij => (hr _ _ (hv hij)).2.1)
    (disjoint_seq (f := C) fun i j hij => disjoint_left.mpr fun x hi hj =>
      hj.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,hi.1⟩))
  obtain ⟨i,hi⟩ := (hd'.eventually (gt_mem_nhds (half_pos hd))).exists
  have hbig : d/2 ≤ ρ (t (v i)) (C i) := by
    apply le_trans _ ((ρ _).remove ..)
    exact le_trans (by linarith : d/2 ≤ 3*d/4-d/4) (sub_le_sub (hl _ _) (hm i))
  exact (not_lt_of_ge hbig) hi

end BL.CM.Color
