import Lean_Code.Supplements.Almost.Defs
import Lean_Code.AM.Complementation

/-!
# An almost contractively complemented isometric copy on a c₀ sum

The AM-space obstruction transfers through a uniformly complemented
embedding of the original sum. The target, on the other hand, uses
the norm of the new isometric copies on every coordinate.
-/

namespace BL.Q1.Almost

def Conclusion.{v} (ε : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
    (_ : Lattice Y) (_ : IsOrderedAddMonoid Y) (_ : PosSMulMono ℝ Y) (_ : HasSolidNorm Y)
    (J : E →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y),
    LocalCubes E ∧ ExcludesAM.{v} E ∧ (∀ y, P (P y) = P y) ∧ Set.range P = Set.range J ∧
    ‖P‖ < 1 + ε

section
variable (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
variable (Y : ℕ → Type) [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]

theorem transfer.{v} (W : ℕ → Type) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (hw : ExcludesAM.{v} (C0 W)) (a : ℝ)
    (h : ∀ n, ∃ (T : W n →L[ℝ] E n) (R : E n →L[ℝ] W n),
      ‖T‖ ≤ Real.sqrt 2 ∧ ‖R‖ ≤ a⁻¹ ∧ ∀ x, R (T x) = x) : ExcludesAM.{v} (C0 E) := by
  choose T R hT hR he using h
  let J := C0.along W E T hT
  let B := C0.along E W R hR
  have hid (x : C0 W) : B (J x) = x := C0.ext W fun i => he i _
  rintro Z _ _ _ _ _ _ _ hz ⟨U,V,hu⟩
  apply hw Z hz
  exact ⟨U.comp J,B.comp V,fun x => by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hu,hid]⟩

theorem project (a : ℝ) (h : ∀ n, ∃ (J : E n →L[ℝ] Y n) (B : Y n →L[ℝ] E n),
    (∀ x, ‖J x‖ = ‖x‖) ∧ ‖B‖ ≤ 1 + a ∧ ∀ x, B (J x) = x) :
    ∃ (J : C0 E →ₗᵢ[ℝ] C0 Y) (P : C0 Y →L[ℝ] C0 Y), (∀ y, P (P y) = P y) ∧
      Set.range P = Set.range J ∧ ‖P‖ ≤ 1 + a := by
  choose J B hJ hB he using h
  have hc (n : ℕ) : ‖J n‖ ≤ 1 := (J n).opNorm_le_bound zero_le_one fun x =>
    by rw [hJ,one_mul]
  let T := C0.along E Y J hc
  let R := C0.along Y E B hB
  have ht := C0.norm_along E Y J hc
  have hi (x : C0 E) : ‖T x‖ = ‖x‖ := by
    refine le_antisymm (by simpa using T.le_of_opNorm_le ht x) ?_
    apply (C0.norm_le_iff E _ _).mpr
    intro i
    rw [← hJ i]
    exact C0.norm_proj_le Y i (T x)
  have hid (x : C0 E) : R (T x) = x := C0.ext E fun i => he i _
  let U : C0 E →ₗᵢ[ℝ] C0 Y := ⟨T.toLinearMap,hi⟩
  refine ⟨U,T.comp R,fun y => ?_,?_,?_⟩
  · simp only [ContinuousLinearMap.comp_apply, hid]
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨R z,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨T x,show T (R (T x)) = T x by rw [hid]⟩
  · exact (T.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg R) ht).trans
      (C0.norm_along Y E B hB))

end


theorem finish.{v} (ε a : ℝ) (ha : a < ε)
    (h : ∀ n, Block a (Example n)) : Conclusion.{v} ε := by
  unfold Block at h
  choose E eAdd eSpace eComplete Y yAdd ySpace yComplete yLat yOrd yMono ySolid hb using h
  have hl (n : ℕ) : CostLower.{v} (Example n) (n+1) :=
    lower (selected n) (Nat.succ_pos _) (assign _ (Nat.succ_pos n)).choose_spec
  obtain ⟨J,P,hi,hr,hp⟩ := project E Y a fun n => (hb n).2.2
  exact ⟨C0 E, inferInstance, inferInstance, inferInstance, C0 Y, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, J, P,
    C0.localCubes E (fun n => (hb n).1), transfer E Example (exclude_sum Example hl) a (fun n => (hb n).2.1),
    hi,hr, hp.trans_lt (by linarith)⟩

end BL.Q1.Almost
