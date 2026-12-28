import Lean_Code.Free.Universal.Property

/-!
# Changing the universe of a free lattice

A closed lattice generating family gives an explicit cardinal bound. The
extension and generation laws transfer across a lattice isometry, so a
free lattice can be chosen in the universe of the original normed space.
-/

noncomputable section

namespace BL.F1
universe u v w t

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]

/-- A closed lattice generating family bounds the size of the whole space
by sequences of finite terms. -/
theorem Generates.small [IsOrderedAddMonoid F] [HasSolidNorm F]
    {ι : E →ₗᵢ[ℝ] F} (hg : Generates ι) : Small.{u} F := by
  let K := (Term.values ι).topologicalClosure
  have he : K = ⊤ := by
    apply hg _ (Term.values ι).isClosed_topologicalClosure
    · exact fun x => (Term.values ι).le_topologicalClosure
        (show ι x ∈ Term.values ι from ⟨.gen x, rfl⟩)
    · exact fun _ h => Term.closure_abs ι h
  let : Small.{u} ↥K := Term.small_closure ι
  exact small_of_surjective (f := K.subtype) fun y =>
    ⟨⟨y, he.symm ▸ Submodule.mem_top⟩, rfl⟩

/-- A lattice isometry transports a generating family. -/
theorem Generates.transport {ι : E →ₗᵢ[ℝ] F} (h : Generates ι)
    (e : Y ≃ₗᵢ[ℝ] F) (he : ∀ y, e |y| = |e y|) :
    Generates (e.symm.toLinearIsometry.comp ι) := by
  intro D hc hη ha
  have htop : D.map e.toLinearEquiv.toLinearMap = ⊤ := by
    apply h
    · exact e.toHomeomorph.isClosedMap _ hc
    · intro x
      exact Submodule.mem_map.mpr ⟨_, hη x, e.apply_symm_apply _⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨|y|, ha _ hy, he _⟩
  apply eq_top_iff.mpr
  intro y _
  have hy : e y ∈ D.map e.toLinearEquiv.toLinearMap := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨z, hz, heq⟩ := Submodule.mem_map.mp hy
  exact e.injective heq ▸ hz

/-- A lattice isometry also transports the universal extension law. -/
theorem ExtensionLaw.transport {ι : E →ₗᵢ[ℝ] F} {Z : Type t} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Lattice Z] {T : E →L[ℝ] Z}
    (h : ExtensionLaw ι T) (hg : Generates ι)
    (e : Y ≃ₗᵢ[ℝ] F) (he : ∀ y, e |y| = |e y|) :
    ExtensionLaw (e.symm.toLinearIsometry.comp ι) T := by
  let η := e.symm.toLinearIsometry.comp ι
  obtain ⟨A, hA, hAι, nA, _⟩ := h
  let B := A.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hB (y : Y) : B |y| = |B y| := by
    change A (e |y|) = |A (e y)|
    rw [he, hA]
  have hBη (x : E) : B (η x) = T x := by
    change A (e (e.symm (ι x))) = T x
    rw [e.apply_symm_apply, hAι]
  refine ⟨B, hB, hBη, le_antisymm ?_ (norm_le_extension η T B hBη), ?_⟩
  · apply B.opNorm_le_bound (norm_nonneg T)
    intro y
    change ‖A (e y)‖ ≤ _
    simpa only [e.norm_map, nA] using A.le_opNorm (e y)
  · intro V hV hVη
    exact (hg.transport e he).hom_ext hV hB fun x => (hVη x).trans (hBη x).symm

/-- The extension law is preserved by a lattice isometric change of carrier. -/
theorem IsFree.transport {ι : E →ₗᵢ[ℝ] F} (h : IsFree.{u,v,t} ι)
    (e : Y ≃ₗᵢ[ℝ] F) (he : ∀ y, e |y| = |e y|) :
    IsFree.{u,w,t} (e.symm.toLinearIsometry.comp ι) := by
  refine ⟨h.1.transport e he, ?_⟩
  intro Z _ _ _ _ _ _ _ T
  exact (h.2 Z T).transport h.1 e he

/-- A free carrier can be taken in the universe of the given space. -/
theorem exists_free (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : CompleteSpace Z)
      (_ : Lattice Z) (_ : IsOrderedAddMonoid Z) (_ : PosSMulMono ℝ Z) (_ : HasSolidNorm Z)
      (ι : E →ₗᵢ[ℝ] Z), IsFree.{u,u,w} ι := by
  have h := free.{u,w} E
  let : Small.{u} (Free.{u,u} E) := h.1.small
  obtain ⟨Z, _, _, _, _, _, _, _, e, he⟩ := resize.{u,u+1} (Free.{u,u} E)
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, h.transport e he⟩

end BL.F1
