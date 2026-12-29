import Lean_Code.CM.Obstruction.Selection

/-! The finite collection of labels used at each auxiliary coordinate. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Probe.Packet
variable {m : ℕ} {P : Row m →L[ℝ] Row 0} (s : Packet P)

def ok (q : Orbit) := ¬ inside (exceptional s.A) q

def axis (q : Orbit) : Set ℕ :=
  if h : ∃ n, s.A n ∈ (point q).val then (s.A h.choose)ᶜ else whole s.A

theorem unique (r : Free) {n j} (hn : s.A n ∈ r.val) (hj : s.A j ∈ r.val) : n = j := by
  by_contra h
  obtain ⟨_,hi,hk⟩ := Ultrafilter.nonempty_of_mem
    (show s.A n ∩ s.A j ∈ r.val from inter_mem hn hj)
  exact Set.disjoint_left.mp (s.hd h) hi hk

theorem axis_eq {q : Orbit} {j} (h : s.A j ∈ (point q).val) :
    s.axis q = (s.A j)ᶜ := by
  have he : ∃ n, s.A n ∈ (point q).val := ⟨j,h⟩
  rw [axis,dif_pos he,s.unique _ he.choose_spec h]

theorem axis_out {q : Orbit} (hq : s.ok q) : s.axis q ∉ (point q).val := by
  unfold axis
  split
  next h => exact Ultrafilter.compl_notMem_iff.mpr h.choose_spec
  next h =>
    push Not at h
    cases q with
    | none => exact s.avoid
    | some a => exact fun hh => hq ⟨hh,h⟩

theorem axis_cover {q : Orbit} {n} (hn : s.A n ∉ (point q).val) :
    s.A n ⊆ s.axis q := by
  unfold axis
  split
  next h =>
    have hne : n ≠ h.choose := fun he => hn (he.symm ▸ h.choose_spec)
    exact fun _ ht => Set.disjoint_left.mp (s.hd hne) ht
  next => exact subset_iUnion _ _

def mark (q : Orbit) (n : ℕ) : Set ℕ :=
  if inside (s.G n \ s.R n) q ∨ q = none then s.axis q else label s.b (s.A n) q

theorem mark_cover {q : Orbit} {n} (hn : s.A n ∉ (point q).val) :
    s.A n ⊆ s.mark q n := by
  unfold mark
  split
  · exact s.axis_cover hn
  · exact label_superset _ _ _

theorem mark_out {q : Orbit} (hq : s.ok q) {n} (hn : s.A n ∉ (point q).val) :
    s.mark q n ∉ (point q).val := by
  unfold mark
  split
  · exact s.axis_out hq
  · exact label_out s.hb _ _ hn

def pick (q : Orbit) (r : Free) : Set ℕ :=
  if h : ∃ n, s.A n ∈ r.val ∧ s.A n ∉ (point q).val then s.mark q h.choose else s.axis q

theorem pick_eq {q : Orbit} {r : Free} {n} (hr : s.A n ∈ r.val)
    (hn : s.A n ∉ (point q).val) : s.pick q r = s.mark q n := by
  have he : ∃ j, s.A j ∈ r.val ∧ s.A j ∉ (point q).val := ⟨n,hr,hn⟩
  rw [pick,dif_pos he,s.unique _ he.choose_spec.1 hr]

theorem pick_out {q : Orbit} (hq : s.ok q) (r : Free) : s.pick q r ∉ (point q).val := by
  unfold pick
  split
  next h => exact s.mark_out hq h.choose_spec.2
  next => exact s.axis_out hq

theorem pick_cover {q : Orbit} {r : Free} (h : s.axis q ∈ r.val) :
    s.pick q r ∈ r.val := by
  unfold pick
  split
  next he => exact mem_of_superset he.choose_spec.1 (s.mark_cover he.choose_spec.2)
  next => exact h

theorem mark_zero {q : Orbit} (hq : s.ok q) {L : Filter Pt}
    (h : Approaches (point q) (point q) L) :
    ∀ᶠ u in L, ∀ n, s.A n ∉ (point q).val → s.mark q n ∉ u.2 := by
  have hz (B : Set ℕ) (hB : B ∉ (point q).val) : ∀ᶠ u in L, B ∉ u.2 :=
    (h.2 B hB).mono fun _ he hu => hB (he.mp hu)
  have he (n : ℕ) : ∀ᶠ u in L, s.A n ∉ (point q).val → s.mark q n ∉ u.2 := by
    by_cases hn : s.A n ∉ (point q).val
    · exact (hz _ (s.mark_out hq hn)).mono fun _ hu _ => hu
    · exact Filter.Eventually.of_forall fun _ h' => (hn h').elim
  have ho := hz _ (s.axis_out hq)
  cases q with
  | none =>
    filter_upwards [ho] with u hu n _
    simpa [mark] using hu
  | some a =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp (s.later a)
    filter_upwards [ho, hz _ (s.hb a),
      (eventually_all_finset (Finset.range N)).mpr fun n _ => he n] with u hu hb hf n hn
    by_cases hlt : n < N
    · exact hf n (Finset.mem_range.mpr hlt) hn
    by_cases hg : a ∈ s.G n
    · have hnot := hN n (not_lt.mp hlt)
      simpa [mark,inside,hg,hnot] using hu
    · simpa [mark,inside,hg,label,s.cover n a hg] using hb

theorem pick_zero {q : Orbit} (hq : s.ok q) {L : Filter Pt}
    (h : Approaches (point q) (point q) L) :
    ∀ᶠ u in L, s.axis q ∉ u.2 ∧ s.pick q u.1 ∉ u.2 := by
  have ho := s.axis_out hq
  filter_upwards [h.2 _ ho,s.mark_zero hq h] with u he hm
  have hu : s.axis q ∉ u.2 := fun hh => ho (he.mp hh)
  refine ⟨hu, ?_⟩
  unfold pick
  split
  next h => exact hm _ h.choose_spec.2
  next => exact hu

end BL.CM.Probe.Packet
