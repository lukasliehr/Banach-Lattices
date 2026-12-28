import Lean_Code.AM.Blocks.Defs
import Lean_Code.AM.Factor.Bounds

/-! # Exact descriptions on tails of algebraic combinations -/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q1
variable {N : ℕ} (P : Patterns N)

theorem norm_pattern_le (ξ : BL.Q5.Branch) (t : Plane) :
    ‖pattern P ξ t‖ ≤ Real.sqrt 2 * ‖t‖ := by
  apply (norm_le_iff _ _ _).mpr
  intro l
  by_cases h : l ∈ P.B ξ
  · rw [pattern_of_mem P ξ t h]
    exact norm_A_le _ _ _
  · rw [pattern_of_notMem P ξ t h, norm_zero]
    positivity

theorem norm_pattern_unit (ξ : BL.Q5.Branch) (i : Fin 2) :
    ‖pattern P ξ (Pi.single i 1)‖ ≤ 1 := by
  apply (norm_le_iff _ _ _).mpr
  intro l
  by_cases h : l ∈ P.B ξ
  · rw [pattern_of_mem P ξ _ h]
    exact norm_A_unit_le _ _ _
  · rw [pattern_of_notMem P ξ _ h, norm_zero]
    exact zero_le_one

@[simp] theorem basisPattern_zero (ξ : BL.Q5.Branch) : basisPattern P ξ 0 = 0 := by
  apply BoundedContinuousFunction.ext
  intro n
  by_cases h : n ∈ P.B ξ
  · rw [basisPattern_of_mem P ξ _ h, map_zero]
    rfl
  · exact basisPattern_of_notMem P ξ _ h

theorem basisPattern_add (ξ : BL.Q5.Branch) (a b : Plane) :
    basisPattern P ξ (a + b) = basisPattern P ξ a + basisPattern P ξ b := by
  apply BoundedContinuousFunction.ext
  intro n
  rw [BoundedContinuousFunction.add_apply]
  by_cases h : n ∈ P.B ξ
  · simp only [basisPattern_of_mem P ξ _ h, map_add]
  · simp only [basisPattern_of_notMem P ξ _ h, zero_add]

theorem basisPattern_smul (ξ : BL.Q5.Branch) (r : ℝ) (a : Plane) :
    basisPattern P ξ (r • a) = r • basisPattern P ξ a := by
  apply BoundedContinuousFunction.ext
  intro n
  rw [BoundedContinuousFunction.smul_apply]
  by_cases h : n ∈ P.B ξ
  · simp only [basisPattern_of_mem P ξ _ h, map_smul]
  · simp only [basisPattern_of_notMem P ξ _ h, smul_zero]

/-- At each sufficiently late position at most one label of a given
finite family is active. -/
theorem disjoint_tails (s : Finset BL.Q5.Branch) :
    ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ s, ∀ η ∈ s, n ∈ P.B ξ → n ∈ P.B η → ξ = η := by
  refine (eventually_all_finset s).mpr (fun ξ _ =>
    (eventually_all_finset s).mpr (fun η _ => ?_))
  by_cases h : ξ = η
  · exact Eventually.of_forall fun _ _ _ => h
  · have hsmall := (P.inter ξ η h).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hsmall
    filter_upwards [hsmall] with n hn
    exact fun ha hb => (hn ⟨ha,hb⟩).elim


/-- Beyond a finite set the vector equals a sum of the indicated patterns. -/
def HasTail (s : Finset BL.Q5.Branch) (x : X P) : Prop :=
  ∃ c : BL.Q5.Branch → Plane, (∀ ξ ∉ s, c ξ = 0) ∧
    ∀ᶠ n in atTop, x.val n = ∑ ξ ∈ s, basisPattern P ξ (c ξ) n

theorem HasTail.mono {s t : Finset BL.Q5.Branch} {x : X P}
    (h : HasTail P s x) (hst : s ⊆ t) : HasTail P t x := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c, fun ξ hξ => hc _ (fun h => hξ (hst h)), ?_⟩
  filter_upwards [he] with n hn
  exact hn.trans (sum_subset hst fun ξ _ h => by rw [hc _ h, basisPattern_zero]; rfl)

theorem hasTail (x : X P) (hx : x ∈ core P) :
    ∃ s : Finset BL.Q5.Branch, HasTail P s x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨n,i,rfl⟩ | ⟨ξ,t,rfl⟩)
    · refine ⟨∅, 0, by simp, ?_⟩
      filter_upwards [eventually_gt_atTop n] with l hl
      simp [hl.ne']
    · refine ⟨{ξ}, fun η => if η = ξ then t else 0, ?_, ?_⟩
      · intro η h
        simp [show η ≠ ξ by simpa using h]
      · exact Eventually.of_forall fun n => by simp [pattern]
  | zero => exact ⟨∅,0,by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hx⟩ := hx
    obtain ⟨t,hy⟩ := hy
    obtain ⟨a,ha,ha'⟩ := HasTail.mono P hx (subset_union_left (s₂ := t))
    obtain ⟨b,hb,hb'⟩ := HasTail.mono P hy (subset_union_right (s₁ := s))
    refine ⟨s ∪ t, fun ξ => a ξ + b ξ, fun ξ h => by simp [ha _ h, hb _ h], ?_⟩
    filter_upwards [ha',hb'] with n hn hn'
    change x.val n + y.val n = _
    simp only [hn, hn', basisPattern_add, BoundedContinuousFunction.add_apply, sum_add_distrib]
  | smul a x _ hx =>
    obtain ⟨s,c,hc,hx⟩ := hx
    refine ⟨s, fun ξ => a • c ξ, fun ξ h => by simp [hc _ h], ?_⟩
    filter_upwards [hx] with n hn
    change a • x.val n = _
    simp only [hn, Finset.smul_sum, basisPattern_smul, BoundedContinuousFunction.smul_apply]

end BL.Q1
end
