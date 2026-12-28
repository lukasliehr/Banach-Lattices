import Lean_Code.AM.Space.Lattice
import Lean_Code.AM.Selection.Rows

/-!
# Scalar rows and countable exceptional labels

For a fixed functional, finite signs bound the sum of its absolute values on
disjoint unit-ball vectors. Apply this first to the coordinate vectors, then
to finite families of disjoint pattern tails. Passing to the limit over the
common cutoff proves summability of the exceptional coefficients.
-/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q5

variable (P : System) (v : S → V)

private theorem variation {ι : Type*} (φ : X P v →L[ℝ] ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |φ x| ≤ M * ‖x‖) (s : Finset ι)
    (x : ι → X P v) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ j, ∀ i ∈ s, ∀ k ∈ s, (x i).val j ≠ 0 → (x k).val j ≠ 0 → i = k) :
    ∑ i ∈ s, |φ (x i)| ≤ M := by
  let e (i : ι) : ℝ := if φ (x i) < 0 then -1 else 1
  have he (i : ι) : e i * φ (x i) = |φ (x i)| := by
    unfold e
    split
    · next h => simp [abs_of_neg h]
    · next h => simp [abs_of_nonneg (le_of_not_gt h)]
  let y := ∑ i ∈ s, e i • x i
  have hy : ‖y‖ ≤ 1 := by
    apply (norm_le_iff P v y 1).mpr
    intro j
    have hsum : y.val j = ∑ i ∈ s, e i * (x i).val j := by
      change eval P v j (∑ i ∈ s, e i • x i) = _
      rw [map_sum]
      exact sum_congr rfl fun i _ => map_smul (eval P v j) _ _
    rw [hsum]
    by_cases h : ∃ i ∈ s, (x i).val j ≠ 0
    · obtain ⟨i,hi,hi'⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · have he₁ : ‖e i‖ = 1 := by unfold e; split <;> norm_num
        rw [norm_mul, he₁, one_mul]
        exact (apply_le_norm _ _ _ _).trans (hx _)
      · intro k hk hki
        have hzero : (x k).val j = 0 := by_contra fun hn => hki (hs j k hk i hi hn hi')
        rw [hzero, mul_zero]
    · push Not at h
      rw [sum_eq_zero (fun i hi => by rw [h i hi, mul_zero]), norm_zero]
      exact zero_le_one
  have hφ : φ y = ∑ i ∈ s, |φ (x i)| := by
    unfold y
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, he]
  rw [← hφ]
  exact (le_abs_self _).trans ((hbound y).trans (mul_le_of_le_one_right hM hy))

/-- The two scalar entries at each position. -/
def row (φ : X P v →L[ℝ] ℝ) (n : ℕ) : V := fun i => φ (unit P v n i)

theorem row_bound (φ : X P v →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |φ x| ≤ M * ‖x‖) (s : Finset ℕ) :
    ∑ n ∈ s, ‖row P v φ n‖ ≤ M := by
  have h : ∑ j ∈ s ×ˢ (univ : Finset (Fin 2)), |φ (unit P v j.1 j.2)| ≤ M := by
    apply variation P v φ M hM hbound _ (fun j : ℕ × Fin 2 => unit P v j.1 j.2)
      (fun j => (norm_unit ..).le)
    intro j i _ k _ hi hk
    have hi' : j = i := by_contra fun h => hi (by simp [unit_apply, h])
    have hk' : j = k := by_contra fun h => hk (by simp [unit_apply, h])
    exact hi'.symm.trans hk'
  rw [sum_product] at h
  refine (sum_le_sum ?_).trans h
  intro n _
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun i => |φ (unit P v n i)|) (fun _ _ => abs_nonneg _)
    (mem_univ i)

theorem row_summable (φ : X P v →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |φ x| ≤ M * ‖x‖) : Summable (fun n => ‖row P v φ n‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (row_bound P v φ M hM hbound)

theorem row_total (φ : X P v →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |φ x| ≤ M * ‖x‖) : (∑' n, ‖row P v φ n‖) ≤ M :=
  (row_summable P v φ M hM hbound).tsum_le_of_sum_le (row_bound P v φ M hM hbound)

/-- A generator with the first m rows removed. -/
def remaining (ξ : Branch) (m : ℕ) : X P v :=
  pattern P v ξ - ∑ n ∈ range m, ∑ i, (pattern P v ξ).val (n,i) • unit P v n i

theorem remaining_apply (ξ : Branch) (m n : ℕ) (i : Fin 2) :
    (remaining P v ξ m).val (n,i) = if m ≤ n then (pattern P v ξ).val (n,i) else 0 := by
  change eval P v (n,i) (remaining P v ξ m) = _
  rw [remaining]
  rw [map_sub (eval P v (n,i)), map_sum]
  have hterm (l : ℕ) :
      eval P v (n,i) (∑ k, (pattern P v ξ).val (l,k) • unit P v l k) =
        if n = l then (pattern P v ξ).val (n,i) else 0 := by
    rw [map_sum]
    by_cases h : n = l
    · subst l
      simp [map_smul, mul_ite, sum_ite_eq]
    · simp [map_smul, h]
  simp only [hterm, eval_apply, sum_ite_eq, mem_range]
  by_cases hn : m ≤ n <;> simp [hn, not_lt.mpr, lt_of_not_ge]

theorem remaining_bound (hb : ∀ s, ‖v s‖ ≤ 1) (ξ : Branch) (m : ℕ) :
    ‖remaining P v ξ m‖ ≤ 1 := by
  apply (norm_le_iff P v _ _).mpr
  rintro ⟨n,i⟩
  rw [remaining_apply]
  split
  · exact (apply_le_norm P v _ _).trans (norm_pattern P v hb ξ)
  · simp


/-- The exception at a branch after subtracting the scalar row pairing. -/
def residual (φ : X P v →L[ℝ] ℝ) (ξ : Branch) : ℝ :=
  φ (pattern P v ξ) - pairing (row P v φ) (P.gen v ξ)

theorem remaining_limit (hb : ∀ s, ‖v s‖ ≤ 1) (hpos : ∀ s i, 0 ≤ v s i)
    (φ : X P v →L[ℝ] ℝ) (ha : Summable (fun n => ‖row P v φ n‖)) (ξ : Branch) :
    Tendsto (fun m => φ (remaining P v ξ m)) atTop (𝓝 (residual P v φ ξ)) := by
  have hv (n : ℕ) : ‖P.gen v ξ n‖ ≤ 1 := by
    by_cases hn : n ∈ P.B ξ
    · rw [P.gen_of_mem v ξ hn]
      exact hb _
    · rw [P.gen_of_notMem v ξ hn]
      simp
  have hs := (Select.pair_summ ha hv).hasSum.tendsto_sum_nat
  refine ((tendsto_const_nhds (x := φ (pattern P v ξ))).sub hs).congr'
    (Eventually.of_forall ?_)
  intro m
  dsimp only
  rw [remaining, map_sub φ, map_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [map_sum, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, pattern_apply P v hpos, mul_comm]
  rfl

theorem residual_bound (hb : ∀ s, ‖v s‖ ≤ 1) (hpos : ∀ s i, 0 ≤ v s i)
    (φ : X P v →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |φ x| ≤ M * ‖x‖)
    (s : Finset Branch) : ∑ ξ ∈ s, |residual P v φ ξ| ≤ M := by
  have ha := row_summable P v φ M hM hbound
  have hlim := tendsto_finsetSum s fun ξ _ => (remaining_limit P v hb hpos φ ha ξ).abs
  apply le_of_tendsto hlim
  filter_upwards [unique_after P s] with m hm
  refine variation P v φ M hM hbound s (fun ξ => remaining P v ξ m)
    (fun ξ => remaining_bound P v hb ξ m) ?_
  rintro ⟨n,i⟩ ξ hξ η hη h₁ h₂
  rw [remaining_apply] at h₁ h₂
  by_cases hn : m ≤ n
  · rw [if_pos hn] at h₁ h₂
    exact hm n hn ξ hξ η hη (by_contra (fun h => h₁ (basisPattern_off P v ξ h i)))
      (by_contra (fun h => h₂ (basisPattern_off P v η h i)))
  · exact (h₁ (if_neg hn)).elim

/-- The residual family is absolutely summable even over the uncountable
index set of all branches. -/
theorem residual_summable (hb : ∀ s, ‖v s‖ ≤ 1) (hpos : ∀ s i, 0 ≤ v s i)
    (φ : X P v →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |φ x| ≤ M * ‖x‖) :
    Summable (residual P v φ) :=
  Summable.of_abs (summable_of_sum_le (fun _ => abs_nonneg _)
    (residual_bound P v hb hpos φ M hM hbound))

/-- The rows, the exceptional values and their uniform bounds as required
by the simultaneous selection theorem. -/
theorem dual (hb : ∀ s, ‖v s‖ ≤ 1) (hpos : ∀ s i, 0 ≤ v s i)
    (φ : X P v →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |φ x| ≤ M * ‖x‖) :
    ∃ (a : ℕ → V) (β : Branch → ℝ),
      Summable (fun l => ‖a l‖) ∧ (∑' l, ‖a l‖) ≤ 3 * M ∧
      (∀ ξ, |β ξ| ≤ 3 * M) ∧ (Function.support β).Countable ∧
      (∀ n i, φ (unit P v n i) = a n i) ∧
      (∀ ξ, φ (pattern P v ξ) = pairing a (P.gen v ξ) + β ξ) := by
  have h₃ : M ≤ 3 * M := by linarith
  refine ⟨row P v φ, residual P v φ, row_summable P v φ M hM hbound,
    (row_total P v φ M hM hbound).trans h₃, ?_,
    (residual_summable P v hb hpos φ M hM hbound).countable_support,
    fun _ _ => rfl, ?_⟩
  · intro ξ
    simpa using (residual_bound P v hb hpos φ M hM hbound {ξ}).trans h₃
  · intro ξ
    unfold residual
    ring

theorem pairing_single (a : ℕ → V) (n : ℕ) (i : Fin 2) :
    pairing a (Pi.single n (Pi.single i 1)) = a n i := by
  unfold pairing
  rw [tsum_eq_single n]
  · rw [Pi.single_eq_same, dotProduct_single_one]
  · intro l hl
    rw [Pi.single_eq_of_ne hl, dotProduct_zero]

theorem single_tendsto (n : ℕ) (i : Fin 2) :
    Tendsto (Pi.single n (Pi.single i 1) : ℕ → V) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop n] with l hl
  exact (Pi.single_eq_of_ne (M := fun _ : ℕ => V) hl.ne' (Pi.single i 1)).symm

end BL.Q5
end
