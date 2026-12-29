import Lean_Code.FX.Constants

/-!
# Projections onto the canonical copy

The retraction formulation in the public statement and the idempotent
formulation have the same possible norms. In the lattice case the
correspondence also preserves positivity in both directions.
-/
open Set BL.Q8
open scoped BL
noncomputable section
namespace BL.FX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Projection (P : Bidual E →L[ℝ] Bidual E) : Prop :=
  (∀ z, P (P z) = P z) ∧ range P = range (incl E)

private theorem norm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (i : E →L[ℝ] F) (R : G →L[ℝ] E)
    (hi : ∀ x, ‖i x‖ = ‖x‖) : ‖i.comp R‖ = ‖R‖ := by
  refine le_antisymm ((i.comp R).opNorm_le_bound (norm_nonneg R) fun z => ?_)
    (R.opNorm_le_bound (norm_nonneg (i.comp R)) fun z => ?_)
  · rw [ContinuousLinearMap.comp_apply,hi]
    exact R.le_opNorm z
  · rw [← hi]
    exact (i.comp R).le_opNorm z

set_option maxHeartbeats 1200000 in
theorem projection_norm (R : Bidual E →L[ℝ] E) : ‖(incl E).comp R‖ = ‖R‖ :=
  norm_comp (E := E) (F := Bidual E) (G := Bidual E) (incl E) R (fun x => incl_norm x)

theorem projection_iff (P : Bidual E →L[ℝ] Bidual E) :
    Projection P ↔ ∃ R : Bidual E →L[ℝ] E, Retr R ∧ P = (incl E).comp R ∧ ‖P‖ = ‖R‖ := by
  constructor
  · rintro ⟨hid,hran⟩
    have hex (z : Bidual E) : ∃ x, incl E x = P z := by
      change P z ∈ range (incl E)
      rw [← hran]
      exact mem_range_self z
    choose r hr using hex
    have hj : Function.Injective (incl E) := (NormedSpace.inclusionInDoubleDualLi ℝ).injective
    let L : Bidual E →ₗ[ℝ] E :=
      { toFun := r
        map_add' := fun x y => hj (by rw [hr, map_add, map_add, hr, hr])
        map_smul' := fun a x => hj (by rw [hr, map_smul, map_smul, hr]; rfl) }
    have bound (z : Bidual E) : ‖L z‖ ≤ ‖P‖ * ‖z‖ := by
      change ‖r z‖ ≤ _
      rw [← incl_norm,hr]
      exact P.le_opNorm z
    let R := L.mkContinuous ‖P‖ bound
    have he : P = (incl E).comp R := ContinuousLinearMap.ext fun z => (hr z).symm
    refine ⟨R,fun x => hj ?_,he,he ▸ projection_norm R⟩
    change incl E (r (incl E x)) = incl E x
    rw [hr]
    obtain ⟨z,hz⟩ : ∃ z, P z = incl E x := by
      change incl E x ∈ range P
      rw [hran]
      exact mem_range_self x
    rw [← hz,hid]
  · rintro ⟨R,hR,rfl,_⟩
    refine ⟨fun z => ?_,Subset.antisymm ?_ ?_⟩
    · simp [ContinuousLinearMap.comp_apply,hR _]
    · rintro _ ⟨z,rfl⟩
      exact ⟨R z,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨incl E x, congrArg (incl E) (hR x)⟩

theorem exists_projection_iff :
    (∃ P : Bidual E →L[ℝ] Bidual E, Projection P) ↔ ∃ R : Bidual E →L[ℝ] E, Retr R := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨R,hR,_⟩ := (projection_iff P).mp hP
    exact ⟨R,hR⟩
  · rintro ⟨R,hR⟩
    exact ⟨_,(projection_iff _).mpr ⟨R,hR,rfl,projection_norm R⟩⟩

theorem projection_pos [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    (R : Bidual E →L[ℝ] E) :
    (∀ z, 0 ≤ z → 0 ≤ (incl E).comp R z) ↔ ∀ z, 0 ≤ z → 0 ≤ R z := by
  simp only [ContinuousLinearMap.comp_apply,incl_nonneg]

theorem projectionConstants (n : ℕ) (hn : 0 < n) :
    IsLeast {c : ℝ | ∃ P : Bidual (Ek n hn) →L[ℝ] Bidual (Ek n hn), Projection P ∧ ‖P‖ = c} (n : ℝ) ∧
    ∃ P : Bidual (Ek n hn) →L[ℝ] Bidual (Ek n hn),
      Projection P ∧ (∀ z, 0 ≤ z → 0 ≤ P z) ∧ ‖P‖ = (n : ℝ) := by
  obtain ⟨_,_,_,hl,R,hR,hpos,he⟩ := constants n hn
  have hp := (projection_iff _).mpr ⟨R,hR,rfl,projection_norm R⟩
  have hn' := (projection_norm R).trans he
  refine ⟨⟨⟨_,hp,hn'⟩,?_⟩,_,hp,(projection_pos R).mpr hpos,hn'⟩
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨S,hS,_,he⟩ := (projection_iff P).mp hP
  exact (hl S hS).trans_eq he.symm

end BL.FX
