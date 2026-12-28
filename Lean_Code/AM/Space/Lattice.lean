import Lean_Code.AM.Space.Defs

/-! # The norm-closed sublattice of patterns -/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q5

variable (P : System) (v : S → V)

/-- Every fixed finite family has disjoint tails past a common cutoff. -/
theorem unique_after (s : Finset Branch) :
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

private def Expansion (x : Ambient) : Prop :=
  ∃ (s : Finset Branch) (c : Branch → ℝ), (∀ ξ ∉ s, c ξ = 0) ∧
    ∀ᶠ n in atTop, ∀ i, x (n,i) = ∑ ξ ∈ s, c ξ * basisPattern P v ξ (n,i)

private lemma extend_sum {s t : Finset Branch} {c : Branch → ℝ}
    (hc : ∀ ξ ∉ s, c ξ = 0) (h : s ⊆ t) (j : ℕ × Fin 2) :
    ∑ ξ ∈ s, c ξ * basisPattern P v ξ j =
      ∑ ξ ∈ t, c ξ * basisPattern P v ξ j := by
  exact sum_subset h (fun ξ _ hξ => by rw [hc ξ hξ, zero_mul])

/-- In a finite sum all exceptions to the prescribed pattern are supported
on finitely many integer coordinates. -/
private theorem expansion (x : Ambient) (hx : x ∈ raw P v) : Expansion P v x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨n,i,rfl⟩ | ⟨ξ,rfl⟩)
    · refine ⟨∅, 0, by simp, ?_⟩
      filter_upwards [eventually_gt_atTop n] with m hm
      intro j
      simp [basisUnit_apply, hm.ne']
    · refine ⟨{ξ}, fun η => if η = ξ then 1 else 0, ?_, ?_⟩
      · intro η h
        simp [show η ≠ ξ by simpa using h]
      · exact Eventually.of_forall fun n i => by simp
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,c,hc,hx⟩ := hx
    obtain ⟨t,d,hd,hy⟩ := hy
    refine ⟨s ∪ t, fun ξ => c ξ + d ξ, ?_, ?_⟩
    · intro ξ h
      dsimp only
      rw [hc ξ (fun hξ => h (mem_union_left _ hξ)),
          hd ξ (fun hξ => h (mem_union_right _ hξ)), zero_add]
    · filter_upwards [hx,hy] with n hn hn'
      intro i
      rw [BoundedContinuousFunction.add_apply, hn, hn',
          extend_sum P v hc (subset_union_left (s₂ := t)),
          extend_sum P v hd (subset_union_right (s₁ := s))]
      simp only [add_mul, sum_add_distrib]
  | smul a x _ hx =>
    obtain ⟨s,c,hc,hx⟩ := hx
    refine ⟨s, fun ξ => a * c ξ, fun ξ h => by simp [hc ξ h], ?_⟩
    filter_upwards [hx] with n hn
    intro i
    rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, hn, mul_sum]
    exact sum_congr rfl fun ξ _ => (mul_assoc ..).symm

private theorem abs_on_disjoint (s : Finset Branch) (c : Branch → ℝ)
    (n : ℕ) (i : Fin 2) (h : ∀ ξ ∈ s, ∀ η ∈ s,
      n ∈ P.B ξ → n ∈ P.B η → ξ = η) :
    |∑ ξ ∈ s, c ξ * basisPattern P v ξ (n,i)| =
      ∑ ξ ∈ s, |c ξ| * basisPattern P v ξ (n,i) := by
  by_cases hn : ∃ ξ ∈ s, n ∈ P.B ξ
  · obtain ⟨ξ,hξ,hB⟩ := hn
    have hu (a : Branch → ℝ) :
        ∑ η ∈ s, a η * basisPattern P v η (n,i) = a ξ * basisPattern P v ξ (n,i) := by
      apply sum_eq_single_of_mem ξ hξ
      intro η hη hne
      have hoff : n ∉ P.B η := fun h' => hne (h η hη ξ hξ h' hB)
      rw [basisPattern_off P v η hoff, mul_zero]
    rw [hu c, hu (fun η => |c η|), abs_mul,
      abs_of_nonneg (basisPattern_nonneg P v ξ _)]
  · push Not at hn
    have hu (a : Branch → ℝ) :
        ∑ η ∈ s, a η * basisPattern P v η (n,i) = 0 := by
      exact sum_eq_zero fun η hη => by rw [basisPattern_off P v η (hn η hη), mul_zero]
    rw [hu c, hu (fun η => |c η|), abs_zero]

theorem raw_abs {x : Ambient} (hx : x ∈ raw P v) : |x| ∈ raw P v := by
  obtain ⟨s,c,_,he⟩ := expansion P v x hx
  let y := ∑ ξ ∈ s, |c ξ| • basisPattern P v ξ
  have hy : y ∈ raw P v :=
    (raw P v).sum_mem fun ξ _ => (raw P v).smul_mem _ (pattern_raw P v ξ)
  have heq : ∀ᶠ n in atTop, ∀ i, (|x| - y) (n,i) = 0 := by
    filter_upwards [he, unique_after P s] with n hn hu
    intro i
    change |x (n,i)| - y (n,i) = 0
    rw [sub_eq_zero, hn, abs_on_disjoint P v s c n i (hu n le_rfl)]
    simp only [y, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul]
  obtain ⟨N,hN⟩ := eventually_atTop.mp heq
  have hf : (Function.support ⇑(|x| - y)).Finite := by
    apply ((Set.finite_Iio N).prod (Set.finite_univ (α := Fin 2))).subset
    rintro ⟨n,i⟩ hi
    exact ⟨lt_of_not_ge (fun h => hi (hN n h i)), Set.mem_univ _⟩
  exact (sub_add_cancel |x| y) ▸ (raw P v).add_mem (raw_of_finite P v _ hf) hy

theorem carrier_abs {x : Ambient} (hx : x ∈ carrier P v) : |x| ∈ carrier P v := by
  have hclosed : IsClosed {z : Ambient | |z| ∈ carrier P v} :=
    (carrier_closed P v).preimage (show Continuous (fun z : Ambient => |z|) from
      continuous_id.sup continuous_id.neg)
  refine closure_minimal (s := (raw P v : Set Ambient)) ?_ hclosed hx
  intro z hz
  exact (raw P v).le_topologicalClosure (raw_abs P v hz)


private theorem sup_mem {x y : Ambient} (hx : x ∈ carrier P v) (hy : y ∈ carrier P v) :
    x ⊔ y ∈ carrier P v := by
  let M := carrier P v
  rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
  exact M.smul_mem _ (M.add_mem (M.add_mem hx hy) (carrier_abs _ _ (M.sub_mem hy hx)))

private theorem inf_mem {x y : Ambient} (hx : x ∈ carrier P v) (hy : y ∈ carrier P v) :
    x ⊓ y ∈ carrier P v := by
  let M := carrier P v
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
  exact M.smul_mem _ (M.sub_mem (M.add_mem hx hy) (carrier_abs _ _ (M.sub_mem hy hx)))

instance spaceLattice : Lattice (X P v) :=
  Subtype.lattice (P := fun x => x ∈ carrier P v)
    (fun _ _ => sup_mem P v) (fun _ _ => inf_mem P v)

instance spacePositive : PosSMulMono ℝ (X P v) where
  smul_le_smul_of_nonneg_left _ hr x y h j :=
    mul_le_mul_of_nonneg_left (show x.val j ≤ y.val j from h j) hr

instance spaceSolid : HasSolidNorm (X P v) where
  solid := by
    intro x y h
    exact norm_le_norm_of_abs_le_abs (α := Ambient) (show |x.val| ≤ |y.val| from h)

@[simp] theorem abs_apply (x : X P v) (j : ℕ × Fin 2) : (|x|).val j = |x.val j| := rfl

@[simp] theorem sup_apply (x y : X P v) (j : ℕ × Fin 2) :
    (x ⊔ y).val j = max (x.val j) (y.val j) := rfl

@[simp] theorem inf_apply (x y : X P v) (j : ℕ × Fin 2) :
    (x ⊓ y).val j = min (x.val j) (y.val j) := rfl

theorem isAM : BL.IsAMSpace (X P v) := by
  intro x y hx hy
  refine le_antisymm ?_ (max_le ?_ ?_)
  · apply (norm_le_iff P v _ _).mpr
    intro j
    rw [sup_apply, Real.norm_eq_abs, abs_of_nonneg ((show 0 ≤ x.val j from hx j).trans
      (le_max_left _ _))]
    exact max_le_max ((Real.le_norm_self _).trans (apply_le_norm _ _ _ _))
      ((Real.le_norm_self _).trans (apply_le_norm _ _ _ _))
  · apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans le_sup_left)]
    exact le_sup_left
  · apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans le_sup_right)]
    exact le_sup_right

end BL.Q5
end
