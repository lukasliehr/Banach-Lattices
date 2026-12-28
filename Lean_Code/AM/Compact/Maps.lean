import Lean_Code.AM.Compact.Bounds
import Lean_Code.AM.Directions

/-! # The two coordinate maps restrict to the closed spans -/

noncomputable section

namespace BL.Q5.Circular

open Rows

private theorem maps_span {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {A : Set E}
    {M : Submodule ℝ F} (hc : IsClosed (M : Set F)) (ha : ∀ x ∈ A, T x ∈ M)
    {x : E} (hx : x ∈ (Submodule.span ℝ A).topologicalClosure) : T x ∈ M := by
  have h : Submodule.span ℝ A ≤ M.comap T.toLinearMap :=
    Submodule.span_le.mpr (fun x hx => ha x hx)
  exact (Submodule.span ℝ A).topologicalClosure_minimal h (hc.preimage T.continuous) hx

variable (P : System)

theorem row_pattern (ξ : Branch) (n : ℕ) :
    row (basisPattern P v ξ) n = P.gen v ξ n := by
  funext i
  exact pattern_apply P v v_nonneg ξ n i

theorem J_pattern (ξ : Branch) : along J (basisPattern P v ξ) ∈ space P := by
  obtain ⟨f, hf, he⟩ := J_v
  apply basic_mem
  refine Or.inr (Or.inr ⟨ξ, f, hf, ?_⟩)
  apply BoundedContinuousFunction.ext
  rintro ⟨n,r⟩
  rw [along_apply, row_pattern]
  by_cases hn : n ∈ P.B ξ
  · rw [wave_on _ _ _ hn, P.gen_of_mem v ξ hn, he]
  · rw [wave_off _ _ _ hn, P.gen_of_notMem v ξ hn, map_zero]
    rfl

theorem J_mem (x : X P v) : along J x.val ∈ space P := by
  refine maps_span (along J) (A := generators P v) (space_closed P) ?_ x.property
  rintro z (⟨n, i, rfl⟩ | ⟨ξ, rfl⟩)
  · apply basic_mem
    refine Or.inr (Or.inl (finite_along _ _ ?_))
    apply (Set.finite_singleton (n,i)).subset
    intro k hk
    by_contra hne
    exact hk (by rw [basisUnit_apply, if_neg (show k ≠ (n,i) from hne)])
  · exact J_pattern P ξ

theorem B_wave (ξ : Branch) (f : G → ℝ) (hf : ∀ r, f (-r) = f r) :
    along B (wave P ξ f) ∈ carrier P v := by
  obtain ⟨c, hc⟩ := B_even f hf
  have he : along B (wave P ξ f) = c • basisPattern P v ξ := by
    apply BoundedContinuousFunction.ext
    rintro ⟨n,i⟩
    rw [along_apply, BoundedContinuousFunction.smul_apply]
    change B (row (wave P ξ f) n) i = c • row (basisPattern P v ξ) n i
    rw [row_pattern]
    by_cases hn : n ∈ P.B ξ
    · have hrow : row (wave P ξ f) n = fun r => f (r - ((P.s ξ n).val : G)) :=
        funext (wave_on P ξ f hn)
      rw [hrow, hc, P.gen_of_mem v ξ hn]
      rfl
    · have hrow : row (wave P ξ f) n = 0 := funext (wave_off P ξ f hn)
      rw [hrow, map_zero, P.gen_of_notMem v ξ hn]
      simp
  rw [he]
  exact (carrier P v).smul_mem _ (pattern P v ξ).property

theorem B_mem (y : space P) : along B y.val ∈ carrier P v := by
  refine maps_span (along B) (A := basic P) (carrier_closed P v) ?_ y.property
  rintro z (rfl | hz | ⟨ξ, f, hf, rfl⟩)
  · have h : along B 1 = 0 := by
      apply BoundedContinuousFunction.ext
      rintro ⟨n,i⟩
      change B 1 i = 0
      rw [B_one]
      rfl
    rw [h]
    exact (carrier P v).zero_mem
  · exact mem_of_finite P v _ (finite_along _ _ hz)
  · exact B_wave P ξ f hf

def send : X P v →L[ℝ] ↥(space P) :=
  ((along J).comp (carrier P v).subtypeL).codRestrict (space P) (J_mem P)

def recover : ↥(space P) →L[ℝ] X P v :=
  ((along B).comp (space P).subtypeL).codRestrict (carrier P v) (B_mem P)

@[simp] theorem recover_send (x : X P v) : recover P (send P x) = x :=
  Subtype.ext (inverse_along J B B_J x.val)

theorem norm_send (x : X P v) : ‖send P x‖ ≤ Real.sqrt 2 * ‖x‖ :=
  (along J).le_of_opNorm_le ((norm_along_le J).trans norm_J) x.val

theorem norm_recover (y : space P) : ‖recover P y‖ ≤ 2 * ‖y‖ :=
  (along B).le_of_opNorm_le ((norm_along_le B).trans norm_B) y.val

end BL.Q5.Circular
