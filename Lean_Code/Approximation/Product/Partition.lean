import Lean_Code.Approximation.Product.Defs

/-! # The finite-coordinate partitions and their integration rule -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BL.A1

theorem measurable_pref (n : ℕ) : Measurable (pref n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

@[simp] theorem mem_cell (n : ℕ) (p : Prefix n) (x : Ω) :
    x ∈ cell n p ↔ pref n x = p := Iff.rfl

theorem measurableSet_cell (n : ℕ) (p : Prefix n) : MeasurableSet (cell n p) :=
  (measurable_pref n) (measurableSet_singleton p)

theorem disjoint_cell (n : ℕ) : Pairwise (fun i j => Disjoint (cell n i) (cell n j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun x hi hj => hij
    (((mem_cell n i x).mp hi).symm.trans ((mem_cell n j x).mp hj))

theorem iUnion_cell (n : ℕ) : (⋃ p, cell n p) = univ :=
  eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨pref n x, rfl⟩

theorem cell_append {n : ℕ} (p : Prefix n) (y : G (n+1)) :
    cell (n+1) (append p y) = cell n p ∩ {x : Ω | x (n+1) = y} := by
  ext x
  constructor
  · intro hx
    have h := (mem_cell _ _ _).mp hx
    exact ⟨by simpa only [parent_pref, parent_append, mem_cell] using congrArg parent h,
      by simpa only [last_pref, last_append, mem_ofPred_eq] using congrArg last h⟩
  · rintro ⟨hp,hy⟩
    rw [mem_cell, ← append_parent_last (pref (n+1) x), parent_pref, last_pref,
      (mem_cell _ _ _).mp hp, (show x (n+1) = y from hy)]

theorem iUnion_cell_append {n : ℕ} (p : Prefix n) :
    (⋃ y, cell (n+1) (append p y)) = cell n p := by
  ext x
  simp [cell_append]

theorem cell_subset_parent {n : ℕ} (p : Prefix (n+1)) :
    cell (n+1) p ⊆ cell n (parent p) := by
  intro x hx
  exact (mem_cell _ _ _).mpr (congrArg parent ((mem_cell _ _ _).mp hx))

theorem card_prefix (n : ℕ) :
    Fintype.card (Prefix n) = ∏ i : Fin (n+1), Fintype.card (G i.val) :=
  Fintype.card_pi

theorem card_prefix_succ (n : ℕ) :
    Fintype.card (Prefix (n+1)) = Fintype.card (Prefix n) * Fintype.card (G (n+1)) := by
  rw [← Fintype.card_congr (appendEquiv n), Fintype.card_prod]

theorem map_pref (n : ℕ) :
    μ.map (pref n) = Measure.infinitePi (fun i : Fin (n+1) => law i.val) :=
  Measure.map_infinitePi_infinitePi_of_inj (P := law) (f := @Fin.val (n+1)) Fin.val_injective

theorem measureReal_law_singleton (n : ℕ) (x : G n) :
    (law n).real {x} = 1 / Fintype.card (G n) := by
  rw [law, measureReal_def, ProbabilityTheory.uniformOn_univ]
  simp

/-- All prefix cells have the same positive mass. -/
theorem measureReal_cell (n : ℕ) (p : Prefix n) :
    μ.real (cell n p) = 1 / Fintype.card (Prefix n) := by
  have he : μ.real (cell n p) = (μ.map (pref n)).real {p} :=
    (map_measureReal_apply (measurable_pref n) (measurableSet_singleton p)).symm
  rw [he, map_pref, measureReal_def, Measure.infinitePi_singleton_of_fintype,
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def, measureReal_law_singleton]
  rw [Finset.prod_div_distrib, Finset.prod_const_one, card_prefix, Nat.cast_prod]

theorem measureReal_cell_pos (n : ℕ) (p : Prefix n) : 0 < μ.real (cell n p) := by
  rw [measureReal_cell]
  positivity

theorem pref_surjective (n : ℕ) : Function.Surjective (pref n) := by
  intro p
  have h : (cell n p).Nonempty := by
    by_contra! h
    simpa [h] using measureReal_cell_pos n p
  exact h

theorem integrable_pref (n : ℕ) (f : Prefix n → ℝ) :
    Integrable (fun x => f (pref n x)) μ := by
  exact (Integrable.of_finite (μ := μ.map (pref n)) (f := f)).comp_measurable (measurable_pref n)

/-- Integrating a finite table is normalized counting measure. -/
theorem integral_pref (n : ℕ) (f : Prefix n → ℝ) :
    (∫ x, f (pref n x) ∂μ) = (∑ p, f p) / Fintype.card (Prefix n) := by
  rw [← integral_map (measurable_pref n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, integral_fintype Integrable.of_finite,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_measureReal_apply (measurable_pref n) (measurableSet_singleton p)]
  change μ.real (cell n p) • f p = _
  rw [measureReal_cell, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm]

variable (C : ∀ n, Codes n)

theorem measurableSet_E (n : ℕ) (j : Rect n) : MeasurableSet (E C n j) :=
  (measurable_pi_apply n) ((Set.toFinite {x : G n | (C n).π j.1 x = j.2}).measurableSet)

theorem measurableSet_sign (n : ℕ) (t : Label n) (v : ℝ) :
    MeasurableSet {w : Ω | σ C n t (w (n+1)) = v} :=
  (measurable_pi_apply (n+1)) ((Set.toFinite {x : G (n+1) | σ C n t x = v}).measurableSet)

theorem measurableSet_A (n : ℕ) (j : Rect n) : MeasurableSet (A C n j) :=
  (measurableSet_E C n j).inter (measurableSet_sign C n _ _)

theorem measurableSet_B (n : ℕ) (j : Rect n) : MeasurableSet (B C n j) :=
  (measurableSet_E C n j).inter (measurableSet_sign C n _ _)

theorem disjoint_AB (n : ℕ) (j : Rect n) : Disjoint (A C n j) (B C n j) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨_, hx⟩ ⟨_, hy⟩
  have : (1 : ℝ) = -1 := Eq.trans (Eq.symm hx) hy
  norm_num at this

theorem sign_cases (n : ℕ) (t : Label n) (x : G (n+1)) :
    σ C n t x = 1 ∨ σ C n t x = -1 := by
  unfold σ Walsh.χ
  split_ifs <;> norm_num

theorem union_AB (n : ℕ) (j : Rect n) : A C n j ∪ B C n j = E C n j := by
  ext x
  rw [A, B, ← inter_union_distrib_left]
  exact ⟨fun h => h.1, fun h => ⟨h, sign_cases C n j.1 (x (n+1))⟩⟩

end BL.A1
