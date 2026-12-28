import Lean_Code.AM.Compact
import Lean_Code.AM.Compact.Rows
import Lean_Code.AM.Directions.Basic

/-!
# An algebra of shifted even functions

For a fixed branch, multiplication amounts to pointwise multiplication of
the original even functions. For distinct branches, the product has finite
support because the supports of the two branches meet in a finite set.
-/

open Set
noncomputable section

namespace BL.Q5.Circular

abbrev U := Rows.Array G

variable (P : System)

/-- Translate the even function according to the color at each active row. -/
def wave (ξ : Branch) (f : G → ℝ) : U :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (P.B ξ).indicator (fun n => f (p.2 - ((P.s ξ n).val : G))) p.1)
    continuous_of_discreteTopology ‖f‖ (by
      rintro ⟨n,r⟩
      by_cases h : n ∈ P.B ξ
      · rw [Set.indicator_of_mem h]
        exact norm_le_pi_norm f _
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact norm_nonneg f)

theorem wave_on (ξ : Branch) (f : G → ℝ) {n : ℕ} (h : n ∈ P.B ξ) (r : G) :
    wave P ξ f (n,r) = f (r - ((P.s ξ n).val : G)) :=
  Set.indicator_of_mem h (fun k => f (r - ((P.s ξ k).val : G)))

theorem wave_off (ξ : Branch) (f : G → ℝ) {n : ℕ} (h : n ∉ P.B ξ) (r : G) :
    wave P ξ f (n,r) = 0 := Set.indicator_of_notMem h (fun k => f (r - ((P.s ξ k).val : G)))

theorem wave_mul (ξ : Branch) (f g : G → ℝ) :
    wave P ξ (f * g) = wave P ξ f * wave P ξ g := by
  apply BoundedContinuousFunction.ext
  rintro ⟨n,r⟩
  rw [BoundedContinuousFunction.mul_apply]
  by_cases h : n ∈ P.B ξ
  · rw [wave_on _ _ _ h, wave_on _ _ _ h, wave_on _ _ _ h]
    rfl
  · rw [wave_off _ _ _ h, wave_off _ _ _ h, zero_mul]

theorem wave_mul_finite {ξ η : Branch} (h : ξ ≠ η) (f g : G → ℝ) :
    (Function.support ⇑(wave P ξ f * wave P η g)).Finite := by
  apply ((P.inter ξ η h).prod (finite_univ (α := G))).subset
  rintro ⟨n,r⟩ hnr
  change wave P ξ f (n,r) * wave P η g (n,r) ≠ 0 at hnr
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · by_contra hn
    exact hnr (by rw [wave_off _ _ _ hn, zero_mul])
  · by_contra hn
    exact hnr (by rw [wave_off _ _ _ hn, mul_zero])

def basic : Set U :=
  {z | z = 1 ∨ (Function.support ⇑z).Finite ∨
    ∃ (ξ : Branch) (f : G → ℝ), (∀ r, f (-r) = f r) ∧ wave P ξ f = z}

def raw : Submodule ℝ U := Submodule.span ℝ (basic P)
def space : Submodule ℝ U := (raw P).topologicalClosure

theorem basic_mul (x : U) (hx : x ∈ basic P) (y : U) (hy : y ∈ basic P) :
    x * y ∈ basic P := by
  rcases hx with rfl | hx | ⟨ξ, f, hf, rfl⟩
  · rwa [one_mul]
  · exact Or.inr (Or.inl (hx.subset (Function.support_mul_subset_left _ _)))
  rcases hy with rfl | hy | ⟨η, g, hg, rfl⟩
  · rw [mul_one]
    exact Or.inr (Or.inr ⟨ξ, f, hf, rfl⟩)
  · exact Or.inr (Or.inl (hy.subset (Function.support_mul_subset_right _ _)))
  by_cases h : ξ = η
  · subst η
    exact Or.inr (Or.inr ⟨ξ, f * g, fun r => by simp [hf r, hg r], wave_mul P ξ f g⟩)
  · exact Or.inr (Or.inl (wave_mul_finite P h f g))

theorem raw_mul (x : U) (hx : x ∈ raw P) (y : U) (hy : y ∈ raw P) :
    x * y ∈ raw P := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (basic_mul P x hx y hy)
    | zero => rw [mul_zero]; exact (raw P).zero_mem
    | add z w _ _ hz hw => rw [mul_add]; exact (raw P).add_mem hz hw
    | smul a z _ hz => rw [mul_smul_comm]; exact (raw P).smul_mem _ hz
  | zero => rw [zero_mul]; exact (raw P).zero_mem
  | add z w _ _ hz hw => rw [add_mul]; exact (raw P).add_mem hz hw
  | smul a z _ hz => rw [smul_mul_assoc]; exact (raw P).smul_mem _ hz

theorem space_closed : IsClosed (space P : Set U) := (raw P).isClosed_topologicalClosure

theorem basic_mem {x : U} (hx : x ∈ basic P) : x ∈ space P :=
  (raw P).le_topologicalClosure (Submodule.subset_span hx)

theorem one_mem : (1 : U) ∈ space P := basic_mem P (Or.inl rfl)

theorem space_mul (x : U) (hx : x ∈ space P) (y : U) (hy : y ∈ space P) :
    x * y ∈ space P :=
  map_mem_closure₂ (f := (· * ·)) continuous_mul hx hy (raw_mul P)

/-- The compact Hausdorff space used for the actual embedding. -/
abbrev K := Model.Space (space P)

def model : C(K P, ℝ) ≃ₗᵢ[ℝ] ↥(space P) :=
  Model.equiv (space P) (space_closed P) (one_mem P) (space_mul P)

end BL.Q5.Circular
