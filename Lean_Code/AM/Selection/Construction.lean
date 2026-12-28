import Lean_Code.AM.Selection.Stage
import Lean_Code.AM.Selection.Order

/-!
# Transfinite choice of supports and colors

The fresh label at each stage avoids every earlier exceptional set and
every previously chosen label. The history passed to the recursion is
an arbitrary family. Its labels are proved injective only after the
recursion has been performed.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

private structure Step (t : Test) (v : S → V) {i : Rank}
    (history : Iio i → Entry) (e : Entry) : Prop where
  fits : Fits t v e
  avoid : ∀ j, e.label ≠ (history j).label ∧ e.label ∉ (history j).bad
  prior : Function.Injective (fun j => (history j).label) →
    ∀ j, (history j).label ∈ e.bad →
      HasLimit (fun n => pairing (t.a (e.r n)) ((history j).vector v))

private theorem step_exists (t : Test) (v : S → V) (hv : ∀ i, ‖v i‖ ≤ 1) {i : Rank}
    (history : Iio i → Entry) : ∃ e, Step t v history e := by
  classical
  obtain ⟨ξ, hξ⟩ := fresh i history
  let tag (j : Iio i) := (history j).label
  let past (η : Branch) : Row :=
    if h : η ∈ range tag then (history h.choose).vector v else 0
  have hp (η : Branch) (l : ℕ) : ‖past η l‖ ≤ 1 := by
    unfold past
    split
    · exact Entry.vector_bound _ hv _
    · simp
  obtain ⟨e, he, hf, hprior⟩ := stage t v hv ξ past hp
  refine ⟨e, hf, by rwa [he], ?_⟩
  intro hi j hj
  have hmem : tag j ∈ range tag := mem_range_self _
  have heq : past (tag j) = (history j).vector v := by
    unfold past
    rw [dif_pos hmem, show hmem.choose = j from hi hmem.choose_spec]
  rw [← heq]
  exact hprior _ hj

/-- All recorded tests are passed by a single family. For another entry,
the limit on its vector is supplied either by avoidance of a countable
set, or by the extra tests on the earlier part of the history. -/
theorem construction (t : Rank → Test) (v : S → V) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ e : Rank → Entry,
      Function.Injective (fun i => (e i).label) ∧
      (∀ i, Fits (t i) v (e i)) ∧
      ∀ i j, j ≠ i →
        HasLimit (fun n => pairing ((t i).a ((e i).r n)) ((e j).vector v)) := by
  let next (i : Rank) (history : ∀ j, j < i → Entry) :=
    (step_exists (t i) v hv (i := i) (fun j => history j j.property)).choose
  let e : Rank → Entry := wellFounded_lt.fix (C := fun _ => Entry) next
  have hstep (i : Rank) : Step (t i) v (i := i) (fun j => e j) (e i) := by
    have he : e i = next i (fun j _ => e j) :=
      WellFounded.fix_eq wellFounded_lt next i
    rw [he]
    exact (step_exists (t i) v hv (i := i) (fun j => e j)).choose_spec
  have hi : Function.Injective (fun i => (e i).label) := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((hstep j).avoid ⟨i,hij⟩).1 he.symm |>.elim
    · exact hij
    · exact ((hstep i).avoid ⟨j,hij⟩).1 he |>.elim
  refine ⟨e, hi, fun i => (hstep i).fits, ?_⟩
  intro i j hji
  by_cases hb : (e j).label ∈ (e i).bad
  · have hlt : j < i := by
      rcases lt_or_gt_of_ne hji with h | h
      · exact h
      · exact (((hstep j).avoid ⟨i, h⟩).2 hb).elim
    exact (hstep i).prior (hi.comp Subtype.val_injective) ⟨j, hlt⟩ hb
  · exact (hstep i).fits.future _ hb _ ((e j).vector_bound hv) ((e j).vector_vanish v)

end BL.Q5.Select
