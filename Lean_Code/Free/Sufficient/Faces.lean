import Lean_Code.Free.Universal.Generated
import Lean_Code.Free.Upgrade.Faces
import Lean_Code.Free.WLD.Basis

/-!
# Countably supported families of rational lattice terms

The vanishing and coordinate bounds for faces of a rational term let us
control the value of every functional with a single positive majorant.
The input vectors may have either sign.
-/

open Set

namespace BL.F8
open BL.F1.Upgrade

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [HasSolidNorm X] in
private theorem face_countable {H : Set X} {f g : X →L[ℝ] ℝ}
    (hg : ∀ x y, |y| ≤ x → |f y| ≤ g x)
    (hc : {x : X | x ∈ H ∧ g |x| ≠ 0}.Countable)
    (j : Term × Finset ℕ) :
    {z : X | z ∈ face H j ∧ f z ≠ 0}.Countable := by
  obtain ⟨p, s⟩ := j
  let D := {x : X | x ∈ H ∧ g |x| ≠ 0}
  let : Countable D := hc.to_subtype
  let extend (a : s → D) (i : ℕ) := if hi : i ∈ s then (a ⟨i, hi⟩).val else (0 : X)
  apply (Set.countable_range (fun a : s → D => p.eval (extend a))).mono
  rintro _ ⟨⟨hu, hv, x, hx, rfl⟩, hfx⟩
  obtain ⟨C, _, hbound⟩ := p.coordinate_bound (X := X)
  have hm (i : ℕ) (hi : i ∈ s) : x i ∈ D := by
    refine ⟨hx i, ?_⟩
    intro hz
    have hb := hbound i x (Function.update x i 0)
      (fun l hl => (Function.update_of_ne hl _ _).symm)
    have hzero : p.eval (Function.update x i 0) = 0 :=
      hv _ i hi (Function.update_self _ _ _)
    rw [hzero, sub_zero, Function.update_self, sub_zero] at hb
    have hl := hg _ _ hb
    rw [map_smul, hz, smul_zero] at hl
    exact hfx (abs_nonpos_iff.mp hl)
  let a : s → D := fun i => ⟨x i, hm i i.property⟩
  refine ⟨a, hu (extend a) x ?_⟩
  intro i hi
  simp [extend, hi, a]

private theorem sparse_faces {H : Set X}
    (hH : ∀ g : X →L[ℝ] ℝ, Monotone g → {x : X | x ∈ H ∧ g |x| ≠ 0}.Countable) :
    Support.Sparse (⋃ j, face H j) := by
  intro f
  obtain ⟨g, hg⟩ := majorant f
  have hm : Monotone g := by
    intro x y hxy
    have h := hg (y - x) 0 (by rw [abs_zero]; exact sub_nonneg.mpr hxy)
    simpa [map_sub] using h
  have hc := Set.countable_iUnion (face_countable hg (hH g hm))
  apply hc.mono
  rintro x ⟨hx, hfx⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j, hj, hfx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [PosSMulMono ℝ X] in
private theorem dense_faces (ι : E →ₗᵢ[ℝ] X) (hi : F1.Generates ι)
    {G : Set E} (hd : Dense ((Submodule.span ℝ G) : Set E)) :
    ∀ x : X, x ∈ Support.Hull (⋃ j, face (insert 0 (ι '' G)) j) := by
  let H := insert 0 (ι '' G)
  have h0 : (0 : X) ∈ H := mem_insert _ _
  let M := Term.closedSpan H h0
  have hc : IsClosed (M : Set X) := isClosed_closure
  have hsub : G ⊆ M.comap ι.toLinearMap := by
    intro x hx
    change ι x ∈ closure (Term.values H)
    exact subset_closure (Term.mem_values (mem_insert_of_mem _ (mem_image_of_mem ι hx)))
  have hδ (x : E) : ι x ∈ M := by
    have hp : IsClosed (M.comap ι.toLinearMap : Set E) := hc.preimage ι.continuous
    exact closure_minimal (Submodule.span_le.mpr hsub : Submodule.span ℝ G ≤
      M.comap ι.toLinearMap) hp (hd x)
  have htop : M = ⊤ := hi M hc hδ (fun _ hx => Term.modulus_closed hx)
  have hvalues : Dense (Term.values H) := by
    intro x
    change x ∈ M
    rw [htop]
    exact Submodule.mem_top
  exact hvalues.mono (values_subset_span H)

/-- Countable support on the moduli of generators implies weak Lindelöf
determination of the lattice they generate. -/
theorem wld_of_moduli (ι : E →ₗᵢ[ℝ] X) (hi : F1.Generates ι)
    {G : Set E} (hd : Dense ((Submodule.span ℝ G) : Set E))
    (h : ∀ g : X →L[ℝ] ℝ, Monotone g → {x : E | x ∈ G ∧ g |ι x| ≠ 0}.Countable) :
    WLD X := by
  refine Support.normalize (sparse_faces ?_) (dense_faces ι hi hd)
  intro g hg
  apply ((h g hg).image ι).mono
  rintro x ⟨hx, hne⟩
  rcases hx with rfl | ⟨y, hy, rfl⟩
  · exact (hne (by simp)).elim
  · exact ⟨y, ⟨hy, hne⟩, rfl⟩

end BL.F8
