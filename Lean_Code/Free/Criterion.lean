import Lean_Code.Free.Necessary
import Lean_Code.Free.Sufficient
import Lean_Code.Free.WLD
import Lean_Code.Free.Represent
import Lean_Code.Free.Universal.Small

/-! # The common-support criterion for WLD of the free Banach lattice -/

open MeasureTheory
namespace BL.F8
open BL.F1
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Necessity allows measures on an arbitrary universe. The witnessing set is
fixed before the operator and its measure space are chosen. -/
theorem necessary (h : WLD (Free.{u,u} E)) : CommonSupport.{u,v} E := by
  obtain ⟨G,hG⟩ := inherit (delta.{u,u} E) h
  exact ⟨G,hG.1,hG.2.1,fun _ _ _ T => integral_support hG h T⟩

theorem necessary_separable (h : WCG (Free.{u,u} E)) : WLDAndSeparable.{u,v} E :=
  (separableRangeIff E).mpr (necessary (wcg h))

omit [CompleteSpace E] in
/-- The measure tests in the converse need only be carried out in the
universe of the input. This avoids imposing any size restriction in the
forward implication. -/
theorem sufficient_small (h : CommonSupport.{u,u} E)
    (hr : ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [CompleteSpace Z] [Lattice Z] [IsOrderedAddMonoid Z]
      [PosSMulMono ℝ Z] [HasSolidNorm Z] (f : Z →L[ℝ] ℝ), Monotone f →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (Q : Z →L[ℝ] Lp ℝ 1 μ), ∀ z, ‖Q z‖ = f |z|) : WLD (Free.{u,u} E) := by
  obtain ⟨Z, _, _, _, _, _, _, _, ι, hι⟩ := exists_free.{u,u+1} E
  obtain ⟨J, _, _⟩ := unique_iso (free E) hι
  exact inherit J.toLinearIsometry (h.wld_generated ι hι.1 (hr Z))


omit [CompleteSpace E] in
/-- For the reverse implication the universe of E already suffices. -/
theorem of_common (h : CommonSupport.{u,u} E) : WLD (Free.{u,u} E) :=
  sufficient_small h (fun _ _ _ _ _ _ _ _ => represent)

/-- The three equivalent conditions of F8, and a necessary condition for
weak compact generation. The forward implications work with measures on
carriers of any size, as expressed separately by an independent universe v. -/
theorem main (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (WLD (Free.{u,u} E) ↔ WLDAndSeparable.{u,u} E) ∧
    (WLDAndSeparable.{u,u} E ↔ CommonSupport.{u,u} E) ∧
    (WLD (Free.{u,u} E) → CommonSupport.{u,v} E) ∧
    (WCG (Free.{u,u} E) → WLDAndSeparable.{u,v} E) := by
  refine ⟨?_, separableRangeIff E, necessary, necessary_separable⟩
  rw [separableRangeIff]
  exact ⟨necessary, of_common⟩

end BL.F8
