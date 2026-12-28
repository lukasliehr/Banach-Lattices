import Lean_Code.Core.Dual
import Lean_Code.Core.Band
import Lean_Code.Core.Signs
import Lean_Code.Preduals.Array.Estimates

/-!
# Signed sums and coordinate convergence for A3

A disjoint sequence bounded by one positive vector has uniformly bounded
signed sums. In the coordinate lattice, evaluation at the distinguished
test makes the norm additive on positive vectors.
-/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.A3.Detection

section General
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [NormedSpace ℝ X] [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem disjoint_partial {z : X} (hz : 0 ≤ z) (d : ℕ → X)
    (hp : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ z)
    (hd : Pairwise (fun i j => DisjointVec (d i) (d j))) (s : Finset ℕ) :
    ∑ i ∈ s, d i ≤ z := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have hor : DisjointVec (d i) (∑ j ∈ s, d j) :=
      DisjointVec.sum_right s d fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm
    have he := (DisjointVec.of_nonneg (hp i) (sum_nonneg fun j _ => hp j)).mp hor
    rw [sum_insert hi, ← inf_add_sup, he, zero_add]
    exact sup_le (hu i) ih

theorem signed_disjoint {z : X} (hz : 0 ≤ z) (d : ℕ → X)
    (hp : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ z)
    (hd : Pairwise (fun i j => DisjointVec (d i) (d j)))
    (s : Finset ℕ) (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
    ‖∑ i ∈ s, e i • d i‖ ≤ ‖z‖ := by
  apply norm_le_norm_of_abs_le_abs
  apply (BL.abs_sum_le _ _).trans
  refine (sum_le_sum ?_).trans ((disjoint_partial hz d hp hu hd s).trans (le_abs_self z))
  intro i _
  refine (F1.Upgrade.abs_smul_le _ _).trans ?_
  rw [abs_of_nonneg (hp i)]
  exact smul_le_of_le_one_left (hp i) (he i)

variable [CompleteSpace X]

theorem signed_moduli (v : ℕ → X) (C : ℝ)
    (h : ∀ (s : Finset ℕ) (e : ℕ → ℝ), (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C)
    (s : Finset ℕ) :
    ‖∑ i ∈ s, |v i|‖ ≤ Real.sqrt s.card * (2 * C) := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  obtain ⟨w, _, hw, hs⟩ := Q7.signs v C h n
  have hp : 0 ≤ ∑ i ∈ s, |v i| := sum_nonneg fun i _ => abs_nonneg _
  have hu := norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg hp).le.trans ((hs _ hn).trans (le_abs_self _)))
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))

/-- The same estimate when the signed bound only holds on the first n terms. -/
theorem signed_prefix (v : ℕ → X) (n : ℕ) (C : ℝ)
    (h : ∀ s : Finset ℕ, s ⊆ range n → ∀ e : ℕ → ℝ,
      (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C) :
    ‖∑ i ∈ range n, |v i|‖ ≤ Real.sqrt n * (2 * C) := by
  let w (i : ℕ) := if i < n then v i else 0
  have hb (s : Finset ℕ) (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
      ‖∑ i ∈ s, e i • w i‖ ≤ C := by
    simp only [w, smul_ite, smul_zero, ← sum_filter]
    exact h _ (fun i hi => mem_range.mpr (mem_filter.mp hi).2) e he
  have he : ∑ i ∈ range n, |w i| = ∑ i ∈ range n, |v i| := by
    apply sum_congr rfl
    intro i hi
    rw [show w i = v i from if_pos (mem_range.mp hi)]
  simpa only [he, card_range] using signed_moduli w C hb (range n)

end General

theorem coordinate_null {D : Coordinate} (v : ℕ → D.E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (s : Finset ℕ) (e : ℕ → ℝ), (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right, ← Nat.cofinite_eq_atTop, eventually_cofinite, not_lt]
  by_contra hinf
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / ε)
  have hmpos : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  obtain ⟨s, hs, hcard⟩ := (show {j | ε ≤ ‖v j‖}.Infinite from hinf).exists_subset_card_eq (m ^ 2)
  have he : (m : ℝ) ^ 2 * ε ≤ m * (2 * C) := by
    calc
      _ = ∑ _i ∈ s, ε := by rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
      _ ≤ ∑ i ∈ s, ‖v i‖ := sum_le_sum fun i hi => hs hi
      _ = D.eval D.unit (∑ i ∈ s, |v i|) := by
        rw [map_sum]
        exact sum_congr rfl fun i _ => (D.p_unit (v i)).symm
      _ ≤ ‖∑ i ∈ s, |v i|‖ := (le_abs_self _).trans (D.eval_le _ _)
      _ ≤ _ := by
        simpa only [hcard, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] using
          signed_moduli v C h s
  nlinarith only [he, mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hm) hmpos]

end BL.A3.Detection
