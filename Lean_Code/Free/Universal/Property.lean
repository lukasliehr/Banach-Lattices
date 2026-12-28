import Lean_Code.Free.Universal.Reduction

/-!
# The free Banach lattice property

The family of tests is fixed once, in the universe of the generators.
The universal property holds for targets of arbitrary size. We also
derive uniqueness of free pairs from their extension and generation laws.
-/

noncomputable section

namespace BL.F1
universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]

/-- The extension is unique among all bounded lattice homomorphisms,
including competitors without any prescribed norm bound. -/
def ExtensionLaw (ι : E →ₗᵢ[ℝ] F) (T : E →L[ℝ] Y) : Prop :=
  ∃ U : F →L[ℝ] Y, (∀ z, U |z| = |U z|) ∧ (∀ x, U (ι x) = T x) ∧ ‖U‖ = ‖T‖ ∧
    ∀ V : F →L[ℝ] Y, (∀ z, V |z| = |V z|) → (∀ x, V (ι x) = T x) → V = U

/-- The target universe `w` is separate from the universe of the proposed
free object. -/
def IsFree (ι : E →ₗᵢ[ℝ] F) : Prop :=
  Generates ι ∧
  ∀ (Z : Type w) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (T : E →L[ℝ] Z), ExtensionLaw ι T

omit [Lattice F] [Lattice Y] in
/-- Restriction to an isometric copy gives the lower norm bound. -/
theorem norm_le_extension (ι : E →ₗᵢ[ℝ] F) (T : E →L[ℝ] Y) (U : F →L[ℝ] Y)
    (h : ∀ x, U (ι x) = T x) : ‖T‖ ≤ ‖U‖ := by
  apply T.opNorm_le_bound (norm_nonneg U)
  intro x
  simpa only [h, LinearIsometry.norm_map] using U.le_opNorm (ι x)

/-- If the normalized test for a small factor of `T` is retained, its
coordinate gives an extension on the generated hull. -/
theorem extension_of_factor (g : E →ₗᵢ[ℝ] Ambient.{u,u} E) (T : E →L[ℝ] Y)
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (S : E →L[ℝ] Z) (J : Z →ₗᵢ[ℝ] Y) (hS : ∀ x, J (S x) = T x)
    (hJ : ∀ z, J |z| = |J z|) (h : ∀ x, g x (normalize S) = (normalize S).op x) :
    ExtensionLaw (intoHull g) T := by
  let U := J.toContinuousLinearMap.comp (liftOnHull g S)
  have ha (z : closedHull g) : U |z| = |U z| := by
    change J (liftOnHull g S |z|) = |J (liftOnHull g S z)|
    rw [liftOnHull_abs, hJ]
  have hg (x : E) : U (intoHull g x) = T x := by
    change J (liftOnHull g S (intoHull g x)) = T x
    rw [liftOnHull_eval g S x (h x), hS]
  refine ⟨U, ha, hg, le_antisymm ?_ (norm_le_extension (intoHull g) T U hg), ?_⟩
  · have hnorm : ‖S‖ ≤ ‖T‖ := by
      apply S.opNorm_le_bound (norm_nonneg T)
      intro x
      rw [← J.norm_map, hS]
      exact T.le_opNorm x
    apply U.opNorm_le_bound (norm_nonneg T)
    intro z
    change ‖J (liftOnHull g S z)‖ ≤ _
    rw [J.norm_map]
    exact (liftOnHull g S).le_of_opNorm_le ((norm_liftOnHull_le g S).trans hnorm) z
  · intro V hV hVδ
    exact (generates_hull g).hom_ext hV ha (fun x => (hVδ x).trans (hg x).symm)

/-- Existence of the free real Banach lattice over any real normed space.
The same isometry and the same lattice work for all target universes. -/
theorem free (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsFree.{u,u+1,w} (delta.{u,u} E) := by
  refine ⟨generated, ?_⟩
  intro Z _ _ _ _ _ _ _ T
  obtain ⟨W, _, _, _, _, _, _, _, S, J, hS, hJ⟩ := factor_small T
  exact extension_of_factor (sampleIsometry E) T S J hS hJ (fun _ => rfl)

/-- The product indexed by a prescribed target universe has the extension
law within that universe, even when it is below the source universe. -/
theorem free_at (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsFree.{u,max u (v+1),v} (delta.{u,v} E) := by
  refine ⟨generated, ?_⟩
  intro Z _ _ _ _ _ _ _ T
  exact ⟨extend T, extend_abs T, extend_delta T, norm_extend T, extend_unique T⟩

/-- Mutual norm-preserving extensions are inverses on the two generated
lattices. This argument also applies with a convexity restriction. -/
theorem unique_iso_of_extensions {ι : E →ₗᵢ[ℝ] F} {η : E →ₗᵢ[ℝ] Y}
    (hι : Generates ι) (hη : Generates η)
    (h₁ : ExtensionLaw ι η.toContinuousLinearMap)
    (h₂ : ExtensionLaw η ι.toContinuousLinearMap) :
    ∃! J : F ≃ₗᵢ[ℝ] Y, (∀ z, J |z| = |J z|) ∧ ∀ x, J (ι x) = η x := by
  obtain ⟨A, hA, hAι, nA, huA⟩ := h₁
  obtain ⟨B, hB, hBη, nB, _⟩ := h₂
  change ∀ x, A (ι x) = η x at hAι
  change ∀ x, B (η x) = ι x at hBη
  have hBA : B.comp A = ContinuousLinearMap.id ℝ F := by
    apply hι.hom_ext _ (fun z => rfl)
    · intro x
      change B (A (ι x)) = ι x
      rw [hAι, hBη]
    · intro z
      change B (A |z|) = |B (A z)|
      rw [hA, hB]
  have hAB : A.comp B = ContinuousLinearMap.id ℝ Y := by
    apply hη.hom_ext _ (fun z => rfl)
    · intro x
      change A (B (η x)) = η x
      rw [hBη, hAι]
    · intro z
      change A (B |z|) = |A (B z)|
      rw [hB, hA]
  have he (z : F) : ‖A z‖ = ‖z‖ := by
    apply le_antisymm
    · simpa only [one_mul] using A.le_of_opNorm_le
        (nA.le.trans η.norm_toContinuousLinearMap_le) z
    · have h : B (A z) = z := DFunLike.congr_fun hBA z
      simpa only [h, one_mul] using B.le_of_opNorm_le
        (nB.le.trans ι.norm_toContinuousLinearMap_le) (A z)
  let A' : F →ₗᵢ[ℝ] Y := ⟨A.toLinearMap, he⟩
  have hsurj : Function.Surjective A' := fun y => ⟨B y, DFunLike.congr_fun hAB y⟩
  refine ⟨LinearIsometryEquiv.ofSurjective A' hsurj, ⟨hA, hAι⟩, ?_⟩
  rintro J ⟨hJ, hJι⟩
  have hEq := huA J.toLinearIsometry.toContinuousLinearMap hJ hJι
  exact LinearIsometryEquiv.ext (fun z => DFunLike.congr_fun hEq z)

variable [CompleteSpace F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
variable [CompleteSpace Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- Two free pairs have a unique lattice isometry intertwining their
generators. Each universal property is used with the other pair as target. -/
theorem unique_iso {ι : E →ₗᵢ[ℝ] F} {η : E →ₗᵢ[ℝ] Y}
    (hι : IsFree.{u,v,w} ι) (hη : IsFree.{u,w,v} η) :
    ∃! J : F ≃ₗᵢ[ℝ] Y, (∀ z, J |z| = |J z|) ∧ ∀ x, J (ι x) = η x :=
  unique_iso_of_extensions hι.1 hη.1 (hι.2 Y _) (hη.2 F _)

end BL.F1
