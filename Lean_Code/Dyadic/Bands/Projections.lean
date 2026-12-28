import Lean_Code.Dyadic.Bands.Center
import Lean_Code.Dyadic.Bands.Diagonal
import Lean_Code.Dyadic.Bands.Atoms
import Lean_Code.Dyadic.Tests.Off
import Lean_Code.Dyadic.Fredholm.Projections

/-! # Removing the finite-dimensional part of the central approximants -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : (X →L[ℝ] X) → Prop} {R A : Y →L[ℝ] Y}

theorem IsCentral.vanish (hA : IsCentral A) (hr : Q8.Reflexive Y)
    (hR : IsBandProjection R) (hna : AtomlessOn R) (hs : Inessential S)
    (U : X ≃L[ℝ] Y) (h : S (transport U A)) (x : Y) : A (R x) = 0 := by
  by_contra hn
  obtain ⟨B,V,hb,hne,hsub,heq⟩ := center hr hR hA ⟨x,hn⟩
  have hat : AtomlessOn B := by
    intro y hy
    exact hna _ ((congrArg R hy.symm).trans ((hsub _).trans hy))
  have hs' : S (transport U B) := by
    rw [heq,transport_comp]
    exact hs.left _ h
  have hid : IsIdempotentElem B := ContinuousLinearMap.ext hb.idem
  have hi : IsIdempotentElem (transport U B) := by
    change transport U B * transport U B = _
    rw [← map_mul,hid.eq]
  have hfd := transport_finite U.symm (hs.projection_finite hs' hi)
  have he : transport U.symm (transport U B) = B := by ext y; simp [transport_apply]
  rw [he] at hfd
  exact atomless_infinite hr hb hat hne hfd

theorem central_idempotent (hr : Q8.Reflexive Y)
    (hR : IsBandProjection R) (hna : AtomlessOn R) (hs : Inessential S)
    (U : X ≃L[ℝ] Y) (hA : IsCentral A)
    {P : X →L[ℝ] X} (hp : IsIdempotentElem P) (h : S (P - transport U A))
    (hst : ∀ {T}, S T → S (T.comp P)) :
    IsIdempotentElem (transport U (R.comp A)) := by
  have hdef := hs.defect hp h hst
  have hu : S (transport U (A.comp A - A)) := by
    rw [map_sub,transport_comp]
    exact hdef
  have hz := ((hA.comp hA).sub hA).vanish hr hR hna hs U hu
  have hid : (R.comp A) * (R.comp A) = R.comp A := by
    ext x
    have hh := hz x
    rw [sub_apply,ContinuousLinearMap.comp_apply,sub_eq_zero] at hh
    change R (A (R (A x))) = R (A x)
    rw [hA _ hR,hA _ hR,hA _ hR,hR.idem,hh]
  change transport U (R.comp A) * transport U (R.comp A) = _
  rw [← map_mul,hid]

omit [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem IsCentral.sign {A : Y →L[ℝ] Y} (hA : IsCentral A)
    {P : Y →L[ℝ] Y} (hp : IsBandProjection P) (x : Y) :
    BL.Q3.sign P (A x) = A (BL.Q3.sign P x) := by
  rw [sign_apply,sign_apply,map_sub,map_sub,hA P hp]

/-- Every projection whose commutators belong to the test class
can be replaced by a projection in the atomless band. Linearity makes
the replacements simultaneous. -/
theorem projections (hr : Q8.Reflexive Y) (hR : IsBandProjection R)
    (hna : AtomlessOn R) (hfd : FiniteDimensional ℝ (bandCompl R).range)
    {P : Q8.Profile X} (hs : Inessential (K P)) (U : X ≃L[ℝ] Y) :
    ∃ Q : (X →L[ℝ] X) →ₗ[ℝ] (X →L[ℝ] X),
      Q (ContinuousLinearMap.id ℝ X) = transport U R ∧
      (∀ T, ∀ B, IsBandProjection B → ∀ x,
        Q T (transport U (sign B) x) = transport U (sign B) (Q T x)) ∧
      (∀ T x, Q T (transport U R x) = Q T x) ∧
      ∀ T, IsIdempotentElem T → (∀ F, K P (T.comp F - F.comp T)) →
        ProjectionPair (K P) T (Q T) := by
  obtain ⟨D,hid,hcen,hdiag⟩ := diagonal hr P U
  let Q : (X →L[ℝ] X) →ₗ[ℝ] (X →L[ℝ] X) :=
    { toFun := fun T => transport U (R.comp (D (transport U.symm T)))
      map_add' := by intros; rw [map_add,map_add,ContinuousLinearMap.comp_add,map_add]
      map_smul' := by intros; rw [map_smul,map_smul,ContinuousLinearMap.comp_smul,map_smul]; rfl }
  have hq (T) : Q T = transport U (R.comp (D (transport U.symm T))) := rfl
  refine ⟨Q,?_,?_,?_,?_⟩
  · rw [hq,transport_id,hid]
    rfl
  · intro T B hb x
    apply U.injective
    rw [hq,apply_transport,apply_transport,apply_transport,apply_transport]
    exact (((central_of_band hR).comp (hcen _)).sign hb _).symm
  · intro T x
    apply U.injective
    rw [hq,apply_transport,apply_transport,apply_transport,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,← hcen _ R hR,hR.idem]
  intro T ht hcom
  let A := D (transport U.symm T)
  have hA : K P (T - transport U A) := hdiag T (fun B _ => hcom _)
  have hstable : ∀ {F}, K P F → K P (F.comp T) := by
    intro F hF
    simpa only [sub_sub_cancel] using hs.sub (hs.left T hF) (hcom F)
  refine ⟨ht,central_idempotent hr hR hna hs U (hcen _) ht hA hstable,?_,hstable⟩
  have hfinite : FiniteDimensional ℝ ((bandCompl R).comp A).range :=
    Submodule.finiteDimensional_of_le (S₂ := (bandCompl R).range) (by
      rintro _ ⟨x,rfl⟩; exact ⟨A x,rfl⟩)
  have hd : transport U ((bandCompl R).comp A) = transport U A - Q T := by
    rw [hq,← map_sub]
    rfl
  have hh := K.of_finite_rank (P := P) (transport_finite U hfinite)
  rw [hd] at hh
  simpa only [sub_add_sub_cancel] using hs.add hA hh

end BL.Q3
