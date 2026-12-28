import Lean_Code.AM.Compact.Maps

/-!
# Complementation in a compact function space for every system of patterns
-/

noncomputable section

namespace BL.Q5
namespace Circular

variable (P : System)

/-- Sample the two-vectors at all sixteen circle points, then use the
compact model of the resulting function algebra. -/
def embed : X P v →L[ℝ] C(K P, ℝ) :=
  (model P).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (send P)

/-- Restrict back to the original rows and recover the first harmonic. -/
def retract : C(K P, ℝ) →L[ℝ] X P v :=
  (recover P).comp (model P).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem retract_embed (x : X P v) : retract P (embed P x) = x := by
  change recover P (model P ((model P).symm (send P x))) = x
  rw [LinearIsometryEquiv.apply_symm_apply, recover_send]

theorem norm_embed (x : X P v) : ‖embed P x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  change ‖(model P).symm (send P x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact norm_send P x

theorem norm_retract (y : C(K P, ℝ)) : ‖retract P y‖ ≤ 2 * ‖y‖ := by
  change ‖recover P (model P y)‖ ≤ _
  exact (norm_recover P _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- Operator norm bounds for the two factors, with a genuine left inverse. -/
def Controlled (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∃ (T : E →L[ℝ] F) (R : F →L[ℝ] E), ‖T‖ ≤ Real.sqrt 2 ∧ ‖R‖ ≤ 2 ∧ ∀ x, R (T x) = x

private theorem controlled_of_bounds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (R : F →L[ℝ] E)
    (ht : ∀ x, ‖T x‖ ≤ Real.sqrt 2 * ‖x‖) (hr : ∀ y, ‖R y‖ ≤ 2 * ‖y‖)
    (he : ∀ x, R (T x) = x) : Controlled E F :=
  ⟨T, R, T.opNorm_le_bound (Real.sqrt_nonneg _) ht, R.opNorm_le_bound (by norm_num) hr, he⟩

theorem projection_bounds : Controlled (X P v) C(K P, ℝ) :=
  controlled_of_bounds (embed P) (retract P) (norm_embed P) (norm_retract P) (retract_embed P)

end Circular

/-- The selected pattern system can be arbitrary. The compact space and
the two maps are explicit, and the factor bounds are proved separately. -/
theorem projection (P : System) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
      BL.IsComplementedIn (X P v) C(K, ℝ) :=
  ⟨Circular.K P, inferInstance, inferInstance, inferInstance, Circular.embed P,
    Circular.retract P, Circular.retract_embed P⟩

end BL.Q5
