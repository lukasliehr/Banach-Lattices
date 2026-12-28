import Lean_Code.Free.Localize.Total
import Lean_Code.Free.Localize.Projection

/-! # Countable supports of the moduli of free generators -/

namespace BL.F8
open BL.F1 Set
noncomputable section

universe u

/-- Scalar evaluations countably support the generator moduli by the
witness on E. Localizing directly on the witness of the free lattice
transfers this assertion to every continuous linear functional. -/
theorem countableModuli_of_separates {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} (hG : Witness G) (hD : WLD (Free.{u,u} E))
    (hsep : ∀ z : Free.{u,u} E, (∀ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 → evalAt f z = 0) → z = 0)
    (f : Free.{u,u} E →L[ℝ] ℝ) :
    {x : E | x ∈ G ∧ f |delta E x| ≠ 0}.Countable := by
  let V : Set (Free.{u,u} E →L[ℝ] ℝ) := evalAt '' {g : E →L[ℝ] ℝ | ‖g‖ ≤ 1}
  have hne : V.Nonempty := ⟨evalAt (0 : E →L[ℝ] ℝ), 0, by simp, rfl⟩
  have hb : ∀ v ∈ V, ‖v‖ ≤ 1 := by
    rintro _ ⟨g, hg, rfl⟩
    rwa [norm_evalAt]
  have htotal (z : Free.{u,u} E) (h : ∀ v ∈ V, v z = 0) : z = 0 :=
    hsep z (fun g hg => h _ ⟨g,hg,rfl⟩)
  obtain ⟨B,hBV,hBc,hB⟩ := Localize.supportedByCountable hD V hne hb htotal f
  have hcount : (⋃ v ∈ B, {x : E | x ∈ G ∧ v |delta E x| ≠ 0}).Countable := by
    apply hBc.biUnion
    intro v hv
    obtain ⟨g, _, rfl⟩ := hBV hv
    simpa only [evalAt_abs, evalAt_delta, ne_eq, abs_eq_zero] using hG.2.2 g
  apply hcount.mono
  rintro x ⟨hx, hne⟩
  by_contra h
  exact hne (hB _ fun v hv => by
    by_contra hzero
    exact h (mem_iUnion₂.mpr ⟨v,hv,hx,hzero⟩))

end
end BL.F8
