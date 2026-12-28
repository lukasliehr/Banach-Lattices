import Lean_Code.Approximation.Product.Partition
import Lean_Code.Approximation.Codes.Fibers

/-!
# Probabilities of labels, signs and oriented rectangles

All probabilities are real-valued here. The label conditions use either
independent coordinates or a pairwise surjective map on one coordinate.
-/

open MeasureTheory Set
noncomputable section

namespace BL.A1

theorem measureReal_law (n : ℕ) (p : G n → Prop) [DecidablePred p] :
    (law n).real {x | p x} =
      ((Finset.univ.filter p).card : ℝ) / Fintype.card (G n) := by
  have he : {x | p x} = (↑(Finset.univ.filter p) : Set (G n)) := by ext; simp
  rw [he, law, measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset]
  simp

theorem measureReal_coordinate (n : ℕ) (s : Set (G n)) :
    μ.real {x : Ω | x n ∈ s} = (law n).real s := by
  have hm : μ.map (fun x : Ω => x n) = law n := Measure.infinitePi_map_eval law n
  exact (map_measureReal_apply (μ := μ) (measurable_pi_apply n)
    (Set.toFinite s).measurableSet).symm.trans (congrArg (fun m => Measure.real m s) hm)

theorem measureReal_two_coordinates {n m : ℕ} (h : n ≠ m)
    (s : Set (G n)) (t : Set (G m)) :
    μ.real ({x : Ω | x n ∈ s} ∩ {x : Ω | x m ∈ t}) =
      (law n).real s * (law m).real t := by
  let f (x : Ω) := (x n, x m)
  have he : μ.map f = (law n).prod (law m) :=
    Measure.infinitePi_map_eval_prod (P := law) h
  have hm : Measurable f := (measurable_pi_apply n).prodMk (measurable_pi_apply m)
  have hh := map_measureReal_apply (μ := μ) hm (Set.toFinite (s ×ˢ t)).measurableSet
  rw [he, measureReal_prod_prod] at hh
  exact hh.symm

variable (C : ∀ n, Codes n)

theorem law_label (n : ℕ) (j : Rect n) :
    (law n).real {x | (C n).π j.1 x = j.2} = 1 / Fintype.card (H n) := by
  rw [measureReal_law, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast (C n).uniform j.1 j.2

theorem law_label_pair (n : ℕ) (j k : Rect n) (h : j.1 ≠ k.1) :
    (law n).real {x | (C n).π j.1 x = j.2 ∧ (C n).π k.1 x = k.2} =
      1 / ((Fintype.card (H n) : ℝ) * Fintype.card (H n)) := by
  rw [measureReal_law, div_eq_div_iff (by positivity) (by positivity), one_mul, ← sq]
  exact_mod_cast (C n).uniform_pair j.1 k.1 h j.2 k.2

theorem measureReal_E (n : ℕ) (j : Rect n) :
    μ.real (E C n j) = 1 / Fintype.card (H n) :=
  (measureReal_coordinate n {x | (C n).π j.1 x = j.2}).trans (law_label C n j)

theorem sigma_sum (n : ℕ) (t : Label n) : ∑ x, σ C n t x = 0 := by
  simp only [σ, ← Finset.mul_sum, Walsh.sum_zero ((C (n+1)).b_ne t.1), mul_zero]

/-- The nonzero character gives each sign exactly half of the mass. -/
theorem law_sign (n : ℕ) (t : Label n) {v : ℝ} (hv : v = 1 ∨ v = -1) :
    (law (n+1)).real {x | σ C n t x = v} = 1 / 2 := by
  have he (x : G (n+1)) :
      (if σ C n t x = v then (1 : ℝ) else 0) = (1 + v * σ C n t x) / 2 := by
    rcases hv with rfl | rfl <;> rcases sign_cases C n t x with h | h <;> rw [h] <;> norm_num
  have hc : ((Finset.univ.filter fun x => σ C n t x = v).card : ℝ) =
      Fintype.card (G (n+1)) / 2 := by
    calc
      _ = ∑ x, (if σ C n t x = v then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        simp_rw [he]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sigma_sum]
        simp
  rw [measureReal_law, hc]
  field_simp

theorem measureReal_sign (n : ℕ) (t : Label n) {v : ℝ} (hv : v = 1 ∨ v = -1) :
    μ.real {x : Ω | σ C n t (x (n+1)) = v} = 1 / 2 :=
  (measureReal_coordinate (n+1) {x | σ C n t x = v}).trans (law_sign C n t hv)

private theorem side_mass (n : ℕ) (j : Rect n) {v : ℝ} (hv : v = 1 ∨ v = -1) :
    μ.real (E C n j ∩ {x : Ω | σ C n j.1 (x (n+1)) = v}) =
      1 / (2 * Fintype.card (H n)) := by
  have h := measureReal_two_coordinates (Nat.ne_of_lt (Nat.lt_succ_self n))
    {x | (C n).π j.1 x = j.2} {x | σ C n j.1 x = v}
  rw [law_label, law_sign C n j.1 hv, div_mul_div_comm, one_mul, mul_comm] at h
  exact h

theorem measureReal_A (n : ℕ) (j : Rect n) :
    μ.real (A C n j) = 1 / (2 * Fintype.card (H n)) :=
  side_mass C n j (Or.inl rfl)

theorem measureReal_B (n : ℕ) (j : Rect n) :
    μ.real (B C n j) = 1 / (2 * Fintype.card (H n)) :=
  side_mass C n j (Or.inr rfl)

theorem measureReal_A_le (n : ℕ) (j : Rect n) :
    μ.real (A C n j) ≤ 1 / Fintype.card (H n) :=
  (measureReal_mono (show A C n j ⊆ E C n j from inter_subset_left)).trans_eq (measureReal_E C n j)

theorem measureReal_B_le (n : ℕ) (j : Rect n) :
    μ.real (B C n j) ≤ 1 / Fintype.card (H n) :=
  (measureReal_mono (show B C n j ⊆ E C n j from inter_subset_left)).trans_eq (measureReal_E C n j)

/-- An A-side and any B-side intersect in at most the product of the
two full label masses. -/
theorem measureReal_inter_le (n : ℕ) (j : Rect n) (m : ℕ) (k : Rect m) :
    μ.real (A C n j ∩ B C m k) ≤
      1 / ((Fintype.card (H n) : ℝ) * Fintype.card (H m)) := by
  have hle : μ.real (A C n j ∩ B C m k) ≤ μ.real (E C n j ∩ E C m k) :=
    measureReal_mono (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
  by_cases h : n = m
  · subst m
    by_cases hlabel : j.1 = k.1
    · have hdis : Disjoint (A C n j) (B C n k) := by
        refine disjoint_left.mpr ?_
        rintro x ⟨_, hx⟩ ⟨_, hy⟩
        change σ C n j.1 (x (n+1)) = 1 at hx
        rw [hlabel] at hx
        have : (1 : ℝ) = -1 := hx.symm.trans hy
        norm_num at this
      rw [disjoint_iff_inter_eq_empty.mp hdis, measureReal_empty]
      positivity
    · exact hle.trans_eq ((measureReal_coordinate n
        {x | (C n).π j.1 x = j.2 ∧ (C n).π k.1 x = k.2}).trans
        (law_label_pair C n j k hlabel))
  · have hm := measureReal_two_coordinates h
      {x | (C n).π j.1 x = j.2} {x | (C m).π k.1 x = k.2}
    rw [law_label, law_label, div_mul_div_comm, one_mul] at hm
    exact hle.trans_eq hm

end BL.A1
