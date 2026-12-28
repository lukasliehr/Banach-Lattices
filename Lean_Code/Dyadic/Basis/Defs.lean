import Lean_Code.Core.Order

/-! # Unconditional bases and complemented embeddings of real Banach spaces -/

open Filter Topology
noncomputable section

namespace BL.Q6

universe u

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniqueness and existence of unconditionally convergent expansions.
Continuity of the coordinate functionals will be a consequence. -/
def basis (v : ι → X) : Prop :=
  ∀ x : X, ∃! a : ι → ℝ, HasSum (fun i => a i • v i) x

/-- All finite scalar multipliers from the real unit ball are contractions. -/
def OneUnconditional (b : UnconditionalSchauderBasis ι ℝ X) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, |c i| ≤ 1) →
    ∀ x : X, ‖∑ i ∈ s, (c i * b.coord i x) • b i‖ ≤ ‖x‖

/-- A complemented linear embedding into a Banach space with a countable
one-unconditional basis. -/
def Embeds (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
    (b : UnconditionalSchauderBasis ℕ ℝ Y), OneUnconditional b ∧ IsComplementedIn X Y

theorem basis.ne_zero {v : ι → X} (h : basis v) (i : ι) : v i ≠ 0 := by
  classical
  intro hi
  have he : (Pi.single i (1 : ℝ) : ι → ℝ) = 0 := by
    apply (h 0).unique
    · have hzero : (fun j => (Pi.single i (1 : ℝ) : ι → ℝ) j • v j) = fun _ => (0 : X) := by
        ext j
        by_cases hj : j = i
        · simp [hj,hi]
        · simp [Pi.single_eq_of_ne hj]
      rw [hzero]
      exact hasSum_zero
    · simp
  simpa using congrFun he i

theorem basis_of_schauder (b : UnconditionalSchauderBasis ι ℝ X) : basis b.basis := by
  classical
  intro x
  refine ⟨fun i => b.coord i x,b.expansion x,?_⟩
  intro a ha
  funext i
  have h := ha.mapL (b.coord i)
  have ho : ∀ j, j ≠ i → b.coord i (a j • b j) = 0 := by
    intro j hj
    simp [b.ortho, Pi.single_eq_of_ne (Ne.symm hj)]
  have hh := (hasSum_single i ho).unique h
  simpa [b.ortho] using hh

end BL.Q6
