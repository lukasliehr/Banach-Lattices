import Lean_Code.AM.Variation
import Lean_Code.AM.Assign.Defs
import Lean_Code.AM.Factor.Bounds

/-!
# Choosing a label that avoids invisible tails

For a fixed row the infimum of all sufficiently late tail seminorms is
summable over all branch labels. This suffices without commuting limits in
the row index and the cutoff.
-/

open Filter Topology Finset Classical
noncomputable section
namespace BL.Q1
open BL.Q5 (Branch)

variable {N : ℕ} (P : Patterns N)

def single (l : ℕ) (z : V N) : X P := ∑ i, z i • unit P l i

theorem single_apply (l : ℕ) (z : V N) (n : ℕ) :
    (single P l z).val n = if n = l then z else 0 := by
  change eval P n _ = _
  rw [single, map_sum]
  by_cases h : n = l
  · subst l
    ext j
    simp [map_smul, Finset.sum_apply, Pi.single_apply]
  · simp [map_smul, h]

def rem (ξ : Branch) (i : Fin 2) (m : ℕ) : X P :=
  let x := pattern P ξ (Pi.single i 1)
  x - ∑ l ∈ range m, single P l (x.val l)

theorem rem_apply (ξ : Branch) (i : Fin 2) (m n : ℕ) :
    (rem P ξ i m).val n = if m ≤ n then (pattern P ξ (Pi.single i 1)).val n else 0 := by
  change eval P n (rem P ξ i m) = _
  unfold rem
  dsimp only
  change (pattern P ξ (Pi.single i 1)).val n - eval P n (∑ l ∈ range m, single P l ((pattern P ξ (Pi.single i 1)).val l)) = _
  rw [map_sum]
  simp only [eval_apply, single_apply, sum_ite_eq, mem_range]
  by_cases hn : m ≤ n <;> simp [hn, not_lt.mpr, lt_of_not_ge]

theorem pat_le (ξ : Branch) (i : Fin 2) (n : ℕ) :
    ‖(pattern P ξ (Pi.single i 1)).val n‖ ≤ 1 := by
  by_cases h : n ∈ P.B ξ
  · rw [pattern_of_mem _ _ _ h]
    exact norm_A_unit_le _ _ _
  · rw [pattern_of_notMem _ _ _ h]
    simp

theorem rem_bound (ξ : Branch) (i : Fin 2) (m : ℕ) : ‖rem P ξ i m‖ ≤ 1 := by
  apply (norm_le_iff P _ _).mpr
  intro n
  rw [rem_apply]
  split
  · exact pat_le _ _ _ _
  · simp

def Variation (p : Seminorm ℝ (X P)) (C : ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x : ι → X P),
    (∀ e : ι → ℝ, (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • x i‖ ≤ 1) →
    ∑ i ∈ s, p (x i) ≤ C

theorem disjoint_bound {p : Seminorm ℝ (X P)} {C : ℝ} (hp : Variation P p C)
    {ι : Type} (s : Finset ι) (x : ι → X P) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ n j, ∀ i ∈ s, ∀ k ∈ s, (x i).val n j ≠ 0 → (x k).val n j ≠ 0 → i = k) :
    ∑ i ∈ s, p (x i) ≤ C := by
  apply hp
  intro e he
  apply (norm_le_iff _ _ _).mpr
  intro n
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  change ‖eval P n (∑ i ∈ s, e i • x i) j‖ ≤ _
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, eval_apply, smul_eq_mul]
  by_cases h : ∃ i ∈ s, (x i).val n j ≠ 0
  · obtain ⟨i,hi,hi'⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (he _)).trans
        ((entry_le_norm P _ _ _).trans (hx i))
    · intro k hk hki
      have hz : (x k).val n j = 0 := by_contra fun hn => hki (hs n j k hk i hi hn hi')
      rw [hz, mul_zero]
  · push Not at h
    rw [sum_eq_zero (fun i hi => by rw [h i hi, mul_zero]), norm_zero]
    exact zero_le_one


theorem row_sum {p : Seminorm ℝ (X P)} {C : ℝ} (hp : Variation P p C) (s : Finset ℕ) :
    ∑ n ∈ s, ∑ i : I N, p (unit P n i) ≤ C := by
  rw [← sum_product']
  apply disjoint_bound P hp (s ×ˢ (univ : Finset (I N))) (fun j : ℕ × I N => unit P j.1 j.2) (fun _ => (norm_unit ..).le)
  rintro n j ⟨l,i⟩ _ ⟨k,b⟩ _ h h'
  have he (l : ℕ) (i : I N) (hn : (unit P l i).val n j ≠ 0) : (l,i) = (n,j) := by
    have hl : n = l := by_contra fun hc => hn (by simp [hc])
    have hi : j = i := by_contra fun hc => hn (by simp [hl,hc])
    exact Prod.ext hl.symm hi.symm
  exact (he l i h).trans (he k b h').symm

theorem tails_disjoint (s : Finset Branch) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ m, ∀ ξ ∈ s, ∀ η ∈ s,
      n ∈ P.B ξ → n ∈ P.B η → ξ = η := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ s, ∀ η ∈ s,
      n ∈ P.B ξ → n ∈ P.B η → ξ = η := by
    refine (eventually_all_finset s).mpr (fun ξ _ =>
      (eventually_all_finset s).mpr (fun η _ => ?_))
    by_cases h : ξ = η
    · exact Eventually.of_forall fun _ _ _ => h
    · have hsmall := (P.inter ξ η h).eventually_cofinite_notMem
      rw [Nat.cofinite_eq_atTop] at hsmall
      filter_upwards [hsmall] with n hn
      exact fun ha hb => (hn ⟨ha,hb⟩).elim
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop m] with M hM
  exact fun n hn => hm _ (hM.trans hn)

def tailInf (p : Seminorm ℝ (X P)) (i : Fin 2) (l : ℕ) (ξ : Branch) : ℝ :=
  ⨅ m : Set.Ici l, p (rem P ξ i m)

theorem tailInf_sum {p : Seminorm ℝ (X P)} {C : ℝ} (hp : Variation P p C)
    (i : Fin 2) (l : ℕ) : Summable (tailInf P p i l) := by
  apply summable_of_sum_le (fun _ => Real.iInf_nonneg (fun _ => apply_nonneg _ _)) (c := C)
  intro s
  obtain ⟨m, hm, hml⟩ := ((tails_disjoint P s).and (eventually_ge_atTop l)).exists
  have hdis : ∀ n j, ∀ ξ ∈ s, ∀ η ∈ s,
      (rem P ξ i m).val n j ≠ 0 → (rem P η i m).val n j ≠ 0 → ξ = η := by
    intro n j ξ hξ η hη h₁ h₂
    rw [rem_apply] at h₁ h₂
    by_cases hn : m ≤ n
    · rw [if_pos hn] at h₁ h₂
      refine hm n hn ξ hξ η hη (by_contra fun h => h₁ ?_) (by_contra fun h => h₂ ?_)
      · rw [pattern_of_notMem _ _ _ h]; rfl
      · rw [pattern_of_notMem _ _ _ h]; rfl
    · simp [hn] at h₁
  refine le_trans (sum_le_sum ?_) (disjoint_bound P hp _ (fun ξ => rem P ξ i m)
    (fun ξ => rem_bound P ξ i m) hdis)
  intro ξ _
  exact ciInf_le (show BddBelow (Set.range (fun a : Set.Ici l => p (rem P ξ i a))) from
    ⟨0, by rintro _ ⟨a,rfl⟩; exact apply_nonneg _ _⟩) ⟨m,hml⟩


theorem semi_sum {ι : Type} (p : Seminorm ℝ (X P)) (x : ι → X P) (s : Finset ι) :
    p (∑ i ∈ s, x i) ≤ ∑ i ∈ s, p (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

theorem semi_single (p : Seminorm ℝ (X P)) (n : ℕ) (x : V N) (hx : ‖x‖ ≤ 1) :
    p (single P n x) ≤ ∑ i, p (unit P n i) := by
  refine (semi_sum _ _ _ _).trans (sum_le_sum ?_)
  intro i _
  rw [map_smul_eq_mul]
  exact mul_le_of_le_one_left (apply_nonneg _ _) ((norm_le_pi_norm x i).trans hx)

theorem single_active (n : ℕ) (s : Fin 3) (k : Fin N) (t : Plane) :
    single P n (A s k t) - (β N * (t ⬝ᵥ u s)) • unit P n none =
      (t ⬝ᵥ u s) • unit P n (some (k,0)) + (t ⬝ᵥ v s) • unit P n (some (k,1)) := by
  apply X_ext
  intro l
  change (single P n (A s k t)).val l - (β N * (t ⬝ᵥ u s)) • (unit P n none).val l =
    (t ⬝ᵥ u s) • (unit P n (some (k,0))).val l + (t ⬝ᵥ v s) • (unit P n (some (k,1))).val l
  rw [single_apply, unit_apply, unit_apply, unit_apply]
  by_cases h : l = n
  · rw [if_pos h, if_pos h, if_pos h, if_pos h]
    ext i
    rcases i with _|⟨j,i⟩
    · simp
    by_cases hj : j = k
    · subst j
      fin_cases i <;> simp
    · simp [A_other _ _ _ _ hj, hj]
  · simp [h]

theorem active_bound (p : Seminorm ℝ (X P)) (n : ℕ) (s : Fin 3) (k : Fin N) (i : Fin 2) :
    p (single P n (A s k (Pi.single i 1)) - (β N * u s i) • unit P n none) ≤
      p (unit P n (some (k,0))) + p (unit P n (some (k,1))) := by
  let t : Plane := Pi.single i 1
  have he : t ⬝ᵥ u s = u s i := by rw [dotProduct_comm, dotProduct_single_one]
  rw [← he, single_active]
  refine (map_add_le_add p _ _).trans (add_le_add ?_ ?_)
  · rw [map_smul_eq_mul]
    apply mul_le_of_le_one_left (apply_nonneg _ _)
    rw [← A_zero s k t]
    exact (norm_le_pi_norm _ _).trans (norm_A_unit_le s k i)
  · rw [map_smul_eq_mul]
    apply mul_le_of_le_one_left (apply_nonneg _ _)
    rw [← A_one s k t]
    exact (norm_le_pi_norm _ _).trans (norm_A_unit_le s k i)


/-- The selected branch controls every row. The exceptional set can be
chosen before the position on the branch or the cutoff is known. -/
theorem localError (hP : Assigned P) (p : ℕ → Seminorm ℝ (X P)) (C : ℝ)
    (hC : 0 < C) (hp : ∀ n, Variation P (p n) C) :
    ∃ ξ, ∀ n ∈ P.B ξ, ∀ i : Fin 2,
      p n (pattern P ξ (Pi.single i 1) - (β N * u (P.s ξ n) i) • unit P n none)
        ≤ 2 * (C / N) := by
  let D := ⋃ (n : ℕ) (i : Fin 2) (l : ℕ), Function.support (tailInf P (p n) i l)
  have hc : D.Countable := Set.countable_iUnion fun n => Set.countable_iUnion fun i =>
    Set.countable_iUnion fun l => (tailInf_sum P (hp n) i l).countable_support
  obtain ⟨ξ, hξ, hdiag, hoff⟩ := hP (fun n l i => p n (unit P l i)) C hC
    (fun _ _ _ => apply_nonneg _ _) (fun n => row_sum P (hp n)) D hc
  refine ⟨ξ, ?_⟩
  intro n hn i
  have hz : tailInf P (p n) i (n+1) ξ = 0 := by
    by_contra he
    exact hξ (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨n+1,he⟩⟩⟩)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨⟨m,hm⟩,hrem⟩ := exists_lt_of_ciInf_lt (hz.trans_lt hε)
  have hnm : n ∈ range m := mem_range.mpr hm
  let x := pattern P ξ (Pi.single i 1)
  let a := (β N * u (P.s ξ n) i) • unit P n none
  let f (l : ℕ) := single P l (x.val l)
  let t := (range m).erase n
  let s := t.filter (fun l => l ∈ P.B ξ)
  have he : x - a = ((f n - a) + ∑ l ∈ s, f l) + rem P ξ i m := by
    have hu : ∑ l ∈ s, f l = ∑ l ∈ t, f l := by
      refine sum_subset (filter_subset _ _) ?_
      intro l hl hnot
      have h : l ∉ P.B ξ := fun h => hnot (mem_filter.mpr ⟨hl, h⟩)
      simp [f,x,pattern_of_notMem P _ _ h, single]
    change x - a = (f n - a + ∑ l ∈ s, f l) + (x - ∑ l ∈ range m, f l)
    rw [hu, ← add_sum_erase _ f hnm]
    unfold t
    abel
  have h₁ : p n (f n - a) ≤ C / N := by
    unfold f x a
    rw [pattern_of_mem _ _ _ hn]
    exact (active_bound _ _ _ _ _ _).trans (hdiag n hn)
  have h₂ : p n (∑ l ∈ s, f l) ≤ C / N := by
    refine (semi_sum _ _ _ _).trans ((sum_le_sum
      (fun l _ => semi_single P (p n) l (x.val l) (pat_le _ _ _ l))).trans ?_)
    apply hoff n hn s
    intro l hl
    exact ⟨(mem_filter.mp hl).2, (mem_erase.mp (mem_filter.mp hl).1).1⟩
  change p n (x-a) ≤ _
  rw [he, two_mul]
  exact (map_add_le_add _ _ _).trans
    (add_le_add ((map_add_le_add _ _ _).trans (add_le_add h₁ h₂)) hrem.le)

end BL.Q1

