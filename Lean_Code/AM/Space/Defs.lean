import Lean_Code.AM.Selection.Defs
import Lean_Code.Core.Order

/-!
# The AM-space of two-coordinate patterns

All arrays live in the space of bounded continuous real functions on a
discrete countable set. We use absolute values in the pattern constructor
so that the space has lattice instances for every list of directions.
For the positive directions the constructor agrees with the prescribed
patterns.
-/

open Filter Topology Finset
noncomputable section

namespace BL.Q5

abbrev Ambient := BoundedContinuousFunction (ℕ × Fin 2) ℝ

/-- Scalar unit in the ambient space. -/
def basisUnit (n : ℕ) (i : Fin 2) : Ambient :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun j => if j = (n,i) then 1 else 0)
    continuous_of_discreteTopology 1 (by intro j; split <;> norm_num)

@[simp] theorem basisUnit_apply (n : ℕ) (i : Fin 2) (j : ℕ × Fin 2) :
    basisUnit n i j = if j = (n,i) then 1 else 0 := rfl

variable (P : System) (v : S → V)

/-- The positive pattern associated to a branch. -/
def basisPattern (ξ : Branch) : Ambient :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun j => |P.gen v ξ j.1 j.2|)
    continuous_of_discreteTopology ‖v‖ (by
      rintro ⟨n,i⟩
      change ‖|P.gen v ξ n i|‖ ≤ ‖v‖
      rw [norm_abs_eq_norm]
      by_cases hn : n ∈ P.B ξ
      · rw [P.gen_of_mem v ξ hn]
        exact (norm_le_pi_norm _ i).trans (norm_le_pi_norm v _)
      · rw [P.gen_of_notMem v ξ hn]
        simp)

theorem basisPattern_apply (ξ : Branch) (n : ℕ) (i : Fin 2) :
    basisPattern P v ξ (n,i) = |P.gen v ξ n i| := rfl

theorem basisPattern_nonneg (ξ : Branch) (j : ℕ × Fin 2) :
    0 ≤ basisPattern P v ξ j := abs_nonneg _

theorem basisPattern_off (ξ : Branch) {n : ℕ} (hn : n ∉ P.B ξ) (i : Fin 2) :
    basisPattern P v ξ (n,i) = 0 := by
  rw [basisPattern_apply, P.gen_of_notMem v ξ hn]
  simp

def generators : Set Ambient :=
  {x | (∃ n i, basisUnit n i = x) ∨ ∃ ξ, basisPattern P v ξ = x}

def raw : Submodule ℝ Ambient := Submodule.span ℝ (generators P v)

def carrier : Submodule ℝ Ambient := (raw P v).topologicalClosure

abbrev X := ↥(carrier P v)

theorem carrier_closed : IsClosed (carrier P v : Set Ambient) :=
  (raw P v).isClosed_topologicalClosure

instance spaceComplete : CompleteSpace (X P v) :=
  IsClosed.completeSpace_coe (hs := carrier_closed P v)

theorem unit_raw (n : ℕ) (i : Fin 2) : basisUnit n i ∈ raw P v :=
  Submodule.subset_span (Or.inl ⟨n,i,rfl⟩)

theorem pattern_raw (ξ : Branch) : basisPattern P v ξ ∈ raw P v :=
  Submodule.subset_span (Or.inr ⟨ξ,rfl⟩)

def unit (n : ℕ) (i : Fin 2) : X P v :=
  ⟨basisUnit n i, (raw P v).le_topologicalClosure (unit_raw P v n i)⟩

def pattern (ξ : Branch) : X P v :=
  ⟨basisPattern P v ξ, (raw P v).le_topologicalClosure (pattern_raw P v ξ)⟩

@[simp] theorem unit_apply (n : ℕ) (i : Fin 2) (j : ℕ × Fin 2) :
    (unit P v n i).val j = if j = (n,i) then 1 else 0 := rfl

theorem pattern_apply (hpos : ∀ s i, 0 ≤ v s i) (ξ : Branch) (n : ℕ) (i : Fin 2) :
    (pattern P v ξ).val (n,i) = P.gen v ξ n i := by
  apply abs_of_nonneg
  by_cases hn : n ∈ P.B ξ
  · rw [P.gen_of_mem v ξ hn]
    exact hpos _ _
  · rw [P.gen_of_notMem v ξ hn]
    exact le_rfl

theorem norm_le_iff (x : X P v) (c : ℝ) :
    ‖x‖ ≤ c ↔ ∀ j, ‖x.val j‖ ≤ c :=
  BoundedContinuousFunction.norm_le_of_nonempty

theorem apply_le_norm (x : X P v) (j : ℕ × Fin 2) : ‖x.val j‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm _ _

@[simp] theorem norm_unit (n : ℕ) (i : Fin 2) : ‖unit P v n i‖ = 1 := by
  apply le_antisymm
  · apply (norm_le_iff P v _ _).mpr
    intro j
    rw [unit_apply]
    split <;> simp
  · simpa using apply_le_norm P v (unit P v n i) (n,i)

theorem norm_pattern (hb : ∀ s, ‖v s‖ ≤ 1) (ξ : Branch) : ‖pattern P v ξ‖ ≤ 1 := by
  apply (norm_le_iff P v _ _).mpr
  rintro ⟨n,i⟩
  change ‖|P.gen v ξ n i|‖ ≤ 1
  rw [norm_abs_eq_norm]
  by_cases hn : n ∈ P.B ξ
  · rw [P.gen_of_mem v ξ hn]
    exact (norm_le_pi_norm _ _).trans (hb _)
  · rw [P.gen_of_notMem v ξ hn]
    simp

/-- Evaluation on one scalar coordinate. -/
def eval (j : ℕ × Fin 2) : X P v →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ j).comp (carrier P v).subtypeL

@[simp] theorem eval_apply (j : ℕ × Fin 2) (x : X P v) : eval P v j x = x.val j := rfl

theorem X_ext {x y : X P v} (h : ∀ j, x.val j = y.val j) : x = y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

theorem raw_of_finite (x : Ambient) (h : (Function.support ⇑x).Finite) : x ∈ raw P v := by
  let s := h.toFinset
  have he : ∑ j ∈ s, x j • basisUnit j.1 j.2 = x := by
    apply BoundedContinuousFunction.ext
    intro i
    rw [BoundedContinuousFunction.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, basisUnit_apply,
      Prod.mk.eta, mul_ite, mul_one, mul_zero, sum_ite_eq]
    split
    · rfl
    · next hn =>
        have hz : x i = 0 := by_contra fun hne => hn (h.mem_toFinset.mpr hne)
        exact hz.symm
  rw [← he]
  exact (raw P v).sum_mem fun j _ => (raw P v).smul_mem _ (unit_raw P v _ _)

theorem mem_of_finite (x : Ambient) (h : (Function.support ⇑x).Finite) :
    x ∈ carrier P v :=
  (raw P v).le_topologicalClosure (raw_of_finite P v x h)

/-- The coordinate units and the positive patterns have dense linear span. -/
theorem generator_dense : Dense ((Submodule.span ℝ
    {x : X P v | (∃ n i, unit P v n i = x) ∨ ∃ ξ, pattern P v ξ = x}) : Set (X P v)) := by
  intro x
  apply closure_subtype.mpr
  let D := {x : X P v | (∃ n i, unit P v n i = x) ∨ ∃ ξ, pattern P v ξ = x}
  have he : (carrier P v).subtype '' D = generators P v := by
    ext z
    constructor
    · rintro ⟨x, (⟨n,i,rfl⟩ | ⟨ξ,rfl⟩), rfl⟩
      · exact Or.inl ⟨n,i,rfl⟩
      · exact Or.inr ⟨ξ,rfl⟩
    · rintro (⟨n,i,rfl⟩ | ⟨ξ,rfl⟩)
      · exact ⟨unit P v n i, Or.inl ⟨n,i,rfl⟩, rfl⟩
      · exact ⟨pattern P v ξ, Or.inr ⟨ξ,rfl⟩, rfl⟩
  change x.val ∈ closure ((Submodule.map (carrier P v).subtype
    (Submodule.span ℝ D)) : Set Ambient)
  rw [Submodule.map_span, he]
  exact x.property

theorem X_induction (C : X P v → Prop) (hclosed : IsClosed {x | C x})
    (hunit : ∀ n i, C (unit P v n i)) (hpattern : ∀ ξ, C (pattern P v ξ))
    (hzero : C 0) (hadd : ∀ x y, C x → C y → C (x + y))
    (hsmul : ∀ (c : ℝ) x, C x → C (c • x)) (x : X P v) : C x := by
  refine closure_minimal ?_ hclosed (generator_dense P v x)
  intro z hz
  change C z
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with (⟨n,i,rfl⟩ | ⟨ξ,rfl⟩)
    · exact hunit n i
    · exact hpattern ξ
  | zero => exact hzero
  | add z w _ _ hz hw => exact hadd z w hz hw
  | smul c z _ hz => exact hsmul c z hz

end BL.Q5
end
