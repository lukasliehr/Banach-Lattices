import Lean_Code.AM.Factor.Defs
import Lean_Code.AM.Selection.Defs

/-! # The Q1 space of finitely supported vectors and almost disjoint patterns -/

open Finset
noncomputable section

namespace BL.Q1

/-- Almost disjoint supports together with active pairs and three recurring
directions in each support. -/
structure Patterns (N : ℕ) where
  B : BL.Q5.Branch → Set ℕ
  s : BL.Q5.Branch → ℕ → Fin 3
  k : BL.Q5.Branch → ℕ → Fin N
  inter : ∀ ξ η, ξ ≠ η → (B ξ ∩ B η).Finite
  recur : ∀ ξ i, {n | n ∈ B ξ ∧ s ξ n = i}.Infinite

abbrev Ambient (N : ℕ) := BoundedContinuousFunction ℕ (V N)

variable {N : ℕ} (P : Patterns N)

def basisUnit (N : ℕ) (n : ℕ) (i : I N) : Ambient N :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun l => if l = n then Pi.single i 1 else 0)
    continuous_of_discreteTopology 1 (by intro l; split <;> simp [Pi.norm_single])

@[simp] theorem basisUnit_apply (n : ℕ) (i : I N) (l : ℕ) :
    basisUnit N n i l = if l = n then Pi.single i 1 else 0 := rfl

open Classical in
def basisPattern (ξ : BL.Q5.Branch) (t : Plane) : Ambient N :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    ((P.B ξ).indicator fun n => A (P.s ξ n) (P.k ξ n) t)
    continuous_of_discreteTopology ‖fun j : Fin 3 × Fin N => A j.1 j.2 t‖ (by
      intro n
      by_cases h : n ∈ P.B ξ
      · rw [Set.indicator_of_mem h]
        exact norm_le_pi_norm (fun j : Fin 3 × Fin N => A j.1 j.2 t) (P.s ξ n, P.k ξ n)
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact norm_nonneg _)

theorem basisPattern_of_mem (ξ : BL.Q5.Branch) (t : Plane) {n : ℕ} (hn : n ∈ P.B ξ) :
    basisPattern P ξ t n = A (P.s ξ n) (P.k ξ n) t :=
  Set.indicator_of_mem hn (fun m => A (P.s ξ m) (P.k ξ m) t)

theorem basisPattern_of_notMem (ξ : BL.Q5.Branch) (t : Plane) {n : ℕ} (hn : n ∉ P.B ξ) :
    basisPattern P ξ t n = 0 :=
  Set.indicator_of_notMem hn (fun m => A (P.s ξ m) (P.k ξ m) t)

def generators : Set (Ambient N) :=
  {x | (∃ n i, basisUnit N n i = x) ∨ ∃ ξ t, basisPattern P ξ t = x}

def raw : Submodule ℝ (Ambient N) := Submodule.span ℝ (generators P)

def carrier : Submodule ℝ (Ambient N) := (raw P).topologicalClosure

abbrev X := ↥(carrier P)

theorem carrier_closed : IsClosed (carrier P : Set (Ambient N)) :=
  (raw P).isClosed_topologicalClosure

instance spaceComplete : CompleteSpace (X P) :=
  IsClosed.completeSpace_coe (hs := carrier_closed P)

theorem unit_raw (n : ℕ) (i : I N) : basisUnit N n i ∈ raw P :=
  Submodule.subset_span (Or.inl ⟨n,i,rfl⟩)

theorem pattern_raw (ξ : BL.Q5.Branch) (t : Plane) : basisPattern P ξ t ∈ raw P :=
  Submodule.subset_span (Or.inr ⟨ξ,t,rfl⟩)

def unit (n : ℕ) (i : I N) : X P :=
  ⟨basisUnit N n i, (raw P).le_topologicalClosure (unit_raw P n i)⟩

def pattern (ξ : BL.Q5.Branch) (t : Plane) : X P :=
  ⟨basisPattern P ξ t, (raw P).le_topologicalClosure (pattern_raw P ξ t)⟩

@[simp] theorem unit_apply (n : ℕ) (i : I N) (l : ℕ) :
    (unit P n i).val l = if l = n then Pi.single i 1 else 0 := rfl

theorem pattern_of_mem (ξ : BL.Q5.Branch) (t : Plane) {n : ℕ} (hn : n ∈ P.B ξ) :
    (pattern P ξ t).val n = A (P.s ξ n) (P.k ξ n) t := basisPattern_of_mem _ _ _ hn

theorem pattern_of_notMem (ξ : BL.Q5.Branch) (t : Plane) {n : ℕ} (hn : n ∉ P.B ξ) :
    (pattern P ξ t).val n = 0 := basisPattern_of_notMem _ _ _ hn


theorem norm_le_iff (x : X P) (c : ℝ) :
    ‖x‖ ≤ c ↔ ∀ n, ‖x.val n‖ ≤ c :=
  BoundedContinuousFunction.norm_le_of_nonempty

theorem apply_le_norm (x : X P) (n : ℕ) : ‖x.val n‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm _ _

theorem entry_le_norm (x : X P) (n : ℕ) (i : I N) : |x.val n i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (apply_le_norm _ _ _)

@[simp] theorem norm_unit (n : ℕ) (i : I N) : ‖unit P n i‖ = 1 := by
  apply le_antisymm
  · apply (norm_le_iff P _ _).mpr
    intro l
    rw [unit_apply]
    split <;> simp [Pi.norm_single]
  · simpa [Pi.norm_single] using apply_le_norm P (unit P n i) n

def eval (n : ℕ) : X P →L[ℝ] V N :=
  (BoundedContinuousFunction.evalCLM ℝ n).comp (carrier P).subtypeL

@[simp] theorem eval_apply (n : ℕ) (x : X P) : eval P n x = x.val n := rfl

theorem X_ext {x y : X P} (h : ∀ n, x.val n = y.val n) : x = y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

/-- The finite support part is already in the algebraic span. -/
theorem raw_of_finite (x : Ambient N) (hx : (Function.support ⇑x).Finite) :
    x ∈ raw P := by
  let s := hx.toFinset
  have he : ∑ l ∈ s, ∑ i : I N, x l i • basisUnit N l i = x := by
    apply BoundedContinuousFunction.ext
    intro n
    rw [BoundedContinuousFunction.sum_apply]
    have hr (l : ℕ) :
        (∑ i : I N, x l i • basisUnit N l i) n = if n = l then x n else 0 := by
      rw [BoundedContinuousFunction.sum_apply]
      by_cases h : n = l
      · subst l
        ext j
        simp [BoundedContinuousFunction.smul_apply, Finset.sum_apply, Pi.single_apply]
      · simp [BoundedContinuousFunction.smul_apply, h]
    simp only [hr, sum_ite_eq]
    split
    · rfl
    · next hn =>
        have hz : x n = 0 := by_contra fun hne => hn (hx.mem_toFinset.mpr hne)
        exact hz.symm
  rw [← he]
  exact (raw P).sum_mem fun _ _ => (raw P).sum_mem fun _ _ =>
    (raw P).smul_mem _ (unit_raw P _ _)

theorem mem_of_finite (x : Ambient N) (hx : (Function.support ⇑x).Finite) :
    x ∈ carrier P :=
  (raw P).le_topologicalClosure (raw_of_finite P x hx)


/-- The dense linear subspace used in the cube approximations. -/
def core := Submodule.span ℝ
  {x : X P | (∃ n i, unit P n i = x) ∨ ∃ ξ t, pattern P ξ t = x}

theorem generator_dense : Dense ((Submodule.span ℝ
    {x : X P | (∃ n i, unit P n i = x) ∨ ∃ ξ t, pattern P ξ t = x}) : Set (X P)) := by
  intro x
  apply closure_subtype.mpr
  let D := {x : X P | (∃ n i, unit P n i = x) ∨ ∃ ξ t, pattern P ξ t = x}
  have he : (carrier P).subtype '' D = generators P := by
    ext z
    constructor
    · rintro ⟨x, (⟨n,i,rfl⟩ | ⟨ξ,t,rfl⟩), rfl⟩
      · exact Or.inl ⟨n,i,rfl⟩
      · exact Or.inr ⟨ξ,t,rfl⟩
    · rintro (⟨n,i,rfl⟩ | ⟨ξ,t,rfl⟩)
      · exact ⟨unit P n i, Or.inl ⟨n,i,rfl⟩, rfl⟩
      · exact ⟨pattern P ξ t, Or.inr ⟨ξ,t,rfl⟩, rfl⟩
  change x.val ∈ closure ((Submodule.map (carrier P).subtype
    (Submodule.span ℝ D)) : Set (Ambient N))
  rw [Submodule.map_span, he]
  exact x.property

theorem X_induction (C : X P → Prop) (hclosed : IsClosed {x | C x})
    (hunit : ∀ n i, C (unit P n i)) (hpattern : ∀ ξ t, C (pattern P ξ t))
    (hzero : C 0) (hadd : ∀ x y, C x → C y → C (x + y))
    (hsmul : ∀ (c : ℝ) x, C x → C (c • x)) (x : X P) : C x := by
  refine closure_minimal ?_ hclosed (generator_dense P x)
  intro z hz
  change C z
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with (⟨n,i,rfl⟩ | ⟨ξ,t,rfl⟩)
    · exact hunit n i
    · exact hpattern ξ t
  | zero => exact hzero
  | add z w _ _ hz hw => exact hadd z w hz hw
  | smul c z _ hz => exact hsmul c z hz

end BL.Q1
end
