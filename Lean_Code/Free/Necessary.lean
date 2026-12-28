import Lean_Code.Free.Localize
import Lean_Code.Free.Sufficient.Integral

/-! # The common support obstruction for the free Banach lattice -/

open MeasureTheory
namespace BL.F8
open BL.F1
universe u v

/-- The order on the domain is not used. By universality and the real integral,
the support of a map to L¹ is the support of a single functional on the moduli. -/
theorem integral_support {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : Set E} (hG : Witness G) (hD : WLD (Free.{u,u} E))
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} (T : E →L[ℝ] Lp ℝ 1 μ) :
    {x : E | x ∈ G ∧ T x ≠ 0}.Countable := by
  obtain ⟨U,hu,hδ,_,_⟩ := (free E).2 (Lp ℝ 1 μ) T
  have hs := countableModuli hG hD ((integral μ).comp U)
  simpa only [ContinuousLinearMap.comp_apply, hu, integral_abs, hδ, ne_eq, norm_eq_zero] using hs

end BL.F8

