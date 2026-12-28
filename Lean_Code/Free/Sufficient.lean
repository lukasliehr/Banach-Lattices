import Lean_Code.Free.Sufficient.Faces
import Lean_Code.Free.Sufficient.Range

/-!
# From common L¹ supports to weak Lindelöf determination

The representation of each positive functional only needs to recover
the norm of each image. No assumption on the order behavior of the
representing operator is required.
-/

open MeasureTheory
namespace BL.F8
open BL.F1
universe u v w

/-- Apply the common support condition to the representation restricted
to the linear generators, then pass to rational lattice terms. -/
theorem CommonSupport.wld_generated {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (hs : CommonSupport.{u,v} E) (ι : E →ₗᵢ[ℝ] X) (hi : Generates ι)
    (hr : ∀ f : X →L[ℝ] ℝ, Monotone f →
      ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (Q : X →L[ℝ] Lp ℝ 1 μ), ∀ z, ‖Q z‖ = f |z|) : WLD X := by
  obtain ⟨G, _, hd, hG⟩ := hs
  apply wld_of_moduli ι hi hd
  intro f hf
  obtain ⟨Ω, _, μ, Q, hQ⟩ := hr f hf
  apply (hG Ω μ (Q.comp ι.toContinuousLinearMap)).mono
  rintro x ⟨hx, hne⟩
  refine ⟨hx, ?_⟩
  change Q (ι x) ≠ 0
  rw [← norm_ne_zero_iff, hQ]
  exact hne

/-- F8, implication (3) to (1), with the representation theorem as a
separate input. The measure space has the universe of the free lattice. -/
theorem sufficient {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Set E} (hb : Bornology.IsBounded G) (hd : Dense ((Submodule.span ℝ G) : Set E))
    (hs : ∀ (Ω : Type (u+1)) [MeasurableSpace Ω] (μ : Measure Ω)
      (T : E →L[ℝ] Lp ℝ 1 μ), {x : E | x ∈ G ∧ T x ≠ 0}.Countable)
    (hr : ∀ f : Free.{u,u} E →L[ℝ] ℝ, Monotone f →
      ∃ (Ω : Type (u+1)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (Q : Free.{u,u} E →L[ℝ] Lp ℝ 1 μ), ∀ z, ‖Q z‖ = f |z|) :
    WLD (Free.{u,u} E) :=
  CommonSupport.wld_generated ⟨G, hb, hd, hs⟩ (delta E) generated hr

end BL.F8
