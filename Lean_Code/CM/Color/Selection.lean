import Lean_Code.CM.Color.Control
import Lean_Code.CM.Color.Cut

/-! # Fixing a single family of block exclusions -/
open Filter Topology Set
open scoped Classical
noncomputable section
namespace BL.CM.Color

variable {Q T L : Type}

theorem eventually_avoid (s : ℕ → Finset L) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (F : Finset L) : ∀ᶠ i in atTop, Disjoint (s i) F := by
  have he : ∀ᶠ i in atTop, ∀ x ∈ F, x ∉ s i := by
    refine F.eventually_all.mpr fun x _ => ?_
    have h : Set.Subsingleton {i | x ∈ s i} := fun i hi j hj => by
      by_contra hij
      exact Finset.disjoint_left.mp (hd hij) hi hj
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    simpa using h.finite
  exact he.mono fun _ hi => Finset.disjoint_left.mpr fun x hx hx' => hi x hx' hx

theorem cutoff (s : T → Finset L) (ρ : T → Charge Q) (hex : Exhausts s ρ)
    (C : ℕ → Set Q) (hC : Monotone C) {η : ℝ} (hη : 0 < η) (t : ℕ → T)
    (ht : Pairwise fun i j => Disjoint (s (t i)) (s (t j))) (A : ℕ → Set Q)
    (n : ℕ → ℕ) (hl : ∀ i, η ≤ ρ (t i) (A i ∩ C (n i)))
    (hu : ∀ m, ∀ᶠ i in atTop, ρ (t i) ((⋃ j, A j) ∩ C m) < η/2) : False := by
  have step (m : ℕ) : ∀ᶠ i in atTop, η/2 ≤ ρ (t i) (C (n i) \ C m) := by
    filter_upwards [hu m] with i hi
    have h := (ρ (t i)).remove (A i ∩ C (n i)) ((⋃ j, A j) ∩ C m)
    have hsub : (A i ∩ C (n i)) \ ((⋃ j, A j) ∩ C m) ⊆ C (n i) \ C m :=
      fun x hx => ⟨hx.1.2,fun hh => hx.2 ⟨mem_iUnion.mpr ⟨i,hx.1.1⟩,hh⟩⟩
    exact le_trans (by linarith [hl i]) (h.trans ((ρ _).mono hsub))
  let P (x : ℕ × ℕ) := η/2 ≤ ρ (t x.1) (C (n x.1) \ C x.2)
  let R (x y : ℕ × ℕ) := x.1 < y.1 ∧ n x.1 ≤ y.2
  have st (u : Finset (ℕ × ℕ)) (_ : ∀ x ∈ u, P x) : ∃ y, P y ∧ ∀ x ∈ u, R x y := by
    obtain ⟨j,hj,hg⟩ := ((step (u.sup fun x => n x.1)).and
      (eventually_gt_atTop (u.sup Prod.fst))).exists
    exact ⟨(j,_),hj,fun x hx =>
      ⟨(Finset.le_sup (f := Prod.fst) hx).trans_lt hg, Finset.le_sup (f := fun x => n x.1) hx⟩⟩
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists P R st
  let B i := C (n (f i).1) \ C (f i).2
  have hv : StrictMono fun i => (f i).1 := fun i j h => (hr i j h).1
  have dh := hex (fun i => t (f i).1) B (fun _ _ h => ht (hv.injective.ne h))
    (disjoint_seq (f := B) fun i j hij =>
      disjoint_sdiff_right.mono_left (sdiff_subset.trans (hC (hr i j hij).2)))
  obtain ⟨i,hi⟩ := (dh.eventually (gt_mem_nhds (half_pos hη))).exists
  exact (not_lt_of_ge (hf i)) hi


theorem select (s : T → Finset L) (ρ : T → Charge Q) {M : ℝ} (hb : ∀ t, ρ t univ ≤ M)
    (hex : Exhausts s ρ) (valid : (Q → Set ℕ) → Set ℕ → (ℕ → Set Q) → Prop)
    (hchoice : ∀ (ν : Charge Q) {ε : ℝ}, 0 < ε →
      ∃ B W G, valid B W G ∧ ∀ᶠ i in atTop, ν.measure (G i) < ε)
    (legal : (Q → Set ℕ) → Set ℕ → ℕ → T → Prop)
    (hl : ∀ B W G, valid B W G → ∀ (F : Finset L) (h : ℕ),
      ∃ i ≥ h, ∃ t, Disjoint (s t) F ∧ legal B W i t)
    {η : ℝ} (hη : 0 < η) :
    ∃ B W, ∃ R G : ℕ → Set Q, valid B W G ∧ (∀ a, ∀ᶠ n in atTop, a ∉ R n) ∧
      ∀ (n : ℕ) (F : Finset L) (h : ℕ), ∃ i ≥ h, ∃ t,
        Disjoint (s t) F ∧ legal B W i t ∧ ρ t (G i \ R n) < η := by
  obtain ⟨ν,a,ha,hcontrol⟩ := control s ρ hb hex (half_pos hη)
  obtain ⟨C,hC,hU,hcut⟩ := ν.cuts (show 0 < a/4 by positivity)
  let R (n : ℕ) := (C n)ᶜ
  have hR (x) : ∀ᶠ n in atTop, x ∉ R n := (hU x).mono fun _ h hh => hh h
  obtain ⟨δ,hδ,ht⟩ := budget (show 0 < a/4 by positivity)
  choose B W G hv hg using fun i => hchoice ν (hδ i)
  by_contra! h
  have hh (k : ℕ) : ∃ (n : ℕ) (F : Finset L) (u : ℕ), ∀ i ≥ u, ∀ t,
      Disjoint (s t) F → legal (B k) (W k) i t → η ≤ ρ t (G k i ∩ C n) := by
    simpa only [R,sdiff_compl] using h (B k) (W k) R (G k) (hv k) hR
  choose n F u hf using hh
  let P (x : ℕ × ℕ × T) :=
    ν.measure (G x.1 x.2.1) < δ x.1 ∧ η ≤ ρ x.2.2 (G x.1 x.2.1 ∩ C (n x.1))
  let D (x y : ℕ × ℕ × T) := x.1 < y.1 ∧ Disjoint (s x.2.2) (s y.2.2)
  have st (w : Finset (ℕ × ℕ × T)) (_ : ∀ x ∈ w, P x) : ∃ y, P y ∧ ∀ x ∈ w, D x y := by
    let k := w.sup Prod.fst + 1
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hg k)
    obtain ⟨i,hi,t,hd,ht⟩ := hl _ _ _ (hv k) (F k ∪ w.biUnion (fun x => s x.2.2)) (max m (u k))
    refine ⟨(k,i,t),⟨hm i (le_of_max_le_left hi),
      hf k i (le_of_max_le_right hi) t (hd.mono_right Finset.subset_union_left) ht⟩,
      fun x hx => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx),?_⟩⟩
    exact hd.symm.mono_left ((Finset.subset_biUnion_of_mem (fun x => s x.2.2) hx).trans
      Finset.subset_union_right)
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists P D st
  let A (i : ℕ) := G (f i).1 (f i).2.1
  let t (i : ℕ) := (f i).2.2
  have hk : StrictMono fun n => (f n).1 := fun i j h => (hr i j h).1
  have had : Pairwise fun i j => Disjoint (s (t i)) (s (t j)) :=
    disjoint_seq (f := fun i => s (t i)) fun i j hij => (hr i j hij).2
  have hmass : ν.measure (⋃ i, A i) ≤ a/4 := ν.measure_union A fun w =>
    (Finset.sum_le_sum fun i _ => (hf i).1.le).trans (budget_subseq ht hk w)
  apply cutoff s ρ hex C hC hη t had A (fun i => n (f i).1) (fun i => (hf i).2)
  intro m
  obtain ⟨H,hH⟩ := hcontrol ((⋃ i, A i) ∩ C m) (by linarith [hcut m (⋃ i, A i)])
  exact (eventually_avoid (fun i => s (t i)) had H).mono fun _ h => hH _ h

end BL.CM.Color
