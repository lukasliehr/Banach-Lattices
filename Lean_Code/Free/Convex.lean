import Lean_Code.Free.Convex.Product
import Lean_Code.Free.Convex.Endpoints
import Lean_Code.Free.Universal.Small

/-!
# Free Banach lattices with constant-one convexity

The carrier `FreeP p E` and the isometry `deltaP p E` are fixed independently
of the target universe. The exponent may be any extended nonnegative real
at least one.
-/

open scoped ENNReal
noncomputable section

namespace BL.F1
universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- Generation, convexity and the universal extension law for this exponent. -/
def IsFreeP (p : ℝ≥0∞) [Fact (1 ≤ p)] (ι : E →ₗᵢ[ℝ] F) : Prop :=
  PConvex p F ∧ Generates ι ∧
  ∀ (Z : Type w) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z],
    PConvex p Z → ∀ T : E →L[ℝ] Z, ExtensionLaw ι T

/-- Existence for each exponent and every target universe. A small
isometric lattice copy of the range sublattice satisfies the same
convexity tests as the original target. -/
theorem freeP (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsFreeP.{u,u+1,w} p (deltaP p E) := by
  refine ⟨pConvex_free p E, generatedP p E, ?_⟩
  intro Z _ _ _ _ _ _ _ hZ T
  obtain ⟨W, _, _, _, _, _, _, _, S, J, hS, hJ⟩ := factor_small T
  have hw : PConvex p (normalize S).Space := pConvex_of_embedding J hJ hZ
  refine extension_of_factor (Convex.samples p E) T S J hS hJ ?_
  intro x
  exact DFunLike.congr_fun (Convex.selected_eq p (normalize S) hw) x

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- The extension of a given operator into a convex target. -/
def extendP (hY : PConvex p Y) (T : E →L[ℝ] Y) : FreeP p E →L[ℝ] Y :=
  ((freeP p E).2.2 Y hY T).choose

@[simp] theorem extendP_abs (hY : PConvex p Y) (T : E →L[ℝ] Y) (z : FreeP p E) :
    extendP hY T |z| = |extendP hY T z| :=
  ((freeP p E).2.2 Y hY T).choose_spec.1 z

@[simp] theorem extendP_delta (hY : PConvex p Y) (T : E →L[ℝ] Y) (x : E) :
    extendP hY T (deltaP p E x) = T x :=
  ((freeP p E).2.2 Y hY T).choose_spec.2.1 x

@[simp] theorem norm_extendP (hY : PConvex p Y) (T : E →L[ℝ] Y) :
    ‖extendP hY T‖ = ‖T‖ :=
  ((freeP p E).2.2 Y hY T).choose_spec.2.2.1

theorem extendP_unique (hY : PConvex p Y) (T : E →L[ℝ] Y) (V : FreeP p E →L[ℝ] Y)
    (habs : ∀ z, V |z| = |V z|) (hgen : ∀ x, V (deltaP p E x) = T x) :
    V = extendP hY T :=
  ((freeP p E).2.2 Y hY T).choose_spec.2.2.2 V habs hgen

/-- The carrier of the convex free pair can be chosen in the same universe
as the original normed space. -/
theorem exists_freeP (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : CompleteSpace Z)
      (_ : Lattice Z) (_ : IsOrderedAddMonoid Z) (_ : PosSMulMono ℝ Z) (_ : HasSolidNorm Z)
      (ι : E →ₗᵢ[ℝ] Z), IsFreeP.{u,u,w} p ι := by
  have h := freeP.{u,w} p E
  let : Small.{u} (FreeP p E) := h.2.1.small
  obtain ⟨Z, _, _, _, _, _, _, _, e, he⟩ := resize.{u,u+1} (FreeP p E)
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, e.symm.toLinearIsometry.comp (deltaP p E),
    pConvex_of_embedding e.toLinearIsometry he h.1, h.2.1.transport e he, ?_⟩
  intro W _ _ _ _ _ _ _ hW T
  exact (h.2.2 W hW T).transport h.2.1 e he

/-- At exponent one the convex construction gives the ordinary extension law. -/
theorem freeP_one (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsFree.{u,u+1,w} (deltaP 1 E) := by
  refine ⟨generatedP 1 E, ?_⟩
  intro Z _ _ _ _ _ _ _ T
  exact (freeP 1 E).2.2 Z pConvex_one T

/-- The two constructions at exponent one agree up to the canonical
surjective lattice isometry. -/
theorem freeP_one_iso (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃! J : Free.{u,u} E ≃ₗᵢ[ℝ] FreeP 1 E,
      (∀ z, J |z| = |J z|) ∧ ∀ x, J (delta E x) = deltaP 1 E x :=
  unique_iso (free E) (freeP_one E)

/-- The endpoint at infinity is the free AM-space. -/
theorem freeP_top (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BL.IsAMSpace (FreeP ∞ E) ∧ Generates (deltaP ∞ E) ∧
    ∀ (Z : Type w) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z],
      BL.IsAMSpace Z → ∀ T : E →L[ℝ] Z, ExtensionLaw (deltaP ∞ E) T := by
  refine ⟨pConvex_top_iff.mp (pConvex_free ∞ E), generatedP ∞ E, ?_⟩
  intro Z _ _ _ _ _ _ _ hZ T
  exact (freeP ∞ E).2.2 Z (pConvex_top_iff.mpr hZ) T

variable [CompleteSpace F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- Unique lattice isometry between any two free pairs for the same exponent. -/
theorem unique_isoP {ι : E →ₗᵢ[ℝ] F} {η : E →ₗᵢ[ℝ] Y}
    (hι : IsFreeP.{u,v,w} p ι) (hη : IsFreeP.{u,w,v} p η) :
    ∃! J : F ≃ₗᵢ[ℝ] Y, (∀ z, J |z| = |J z|) ∧ ∀ x, J (ι x) = η x :=
  unique_iso_of_extensions hι.2.1 hη.2.1 (hι.2.2 Y hη.1 _) (hη.2.2 F hι.1 _)

end BL.F1
