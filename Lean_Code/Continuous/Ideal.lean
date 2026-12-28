import Mathlib
import Lean_Code.Core.Order

/-!
# Countable order completeness of function ideals

The representative of a countable supremum only has to satisfy the least
upper bound inequalities almost everywhere. No simultaneous choice of
representatives for all possible upper bounds is needed.
-/

namespace BL.Q7

open MeasureTheory

/-- An order embedding with solid range inherits countable order completeness.
No compatibility with addition is needed. Solidity puts each of the two
endpoint moduli in the range, and their preimages have a common upper bound. -/
theorem sigmaComplete_of_solid {Y Z : Type*} [SemilatticeSup Y]
    [AddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z]
    (e : Y ↪o Z)
    (hsolid : ∀ (y : Y) (f : Z), |f| ≤ |e y| → ∃ x, e x = f)
    (hZ : IsDedekindSigmaComplete Z) :
    IsDedekindSigmaComplete Y := by
  intro a ha hb
  have hbound := e.monotone.map_bddAbove hb
  rw [← Set.range_comp] at hbound
  obtain ⟨z, hz⟩ := hZ _ (e.monotone.comp ha) hbound
  rw [Set.range_comp] at hz
  obtain ⟨u, hu⟩ := hb
  have hlo : e (a 0) ≤ z := hz.1 (Set.mem_image_of_mem e ⟨0, rfl⟩)
  have hhi : z ≤ e u := by
    refine hz.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact e.monotone (hu hx)
  obtain ⟨v, hv⟩ := hsolid (a 0) |e (a 0)| (abs_abs _).le
  obtain ⟨w, hw⟩ := hsolid u |e u| (abs_abs _).le
  have hdom : |z| ≤ |e (v ⊔ w)| := by
    refine le_trans (abs_le'.mpr ⟨?_, ?_⟩) (le_abs_self _)
    · exact hhi.trans ((le_abs_self _).trans (hw.symm.le.trans (e.monotone le_sup_right)))
    · exact (neg_le_neg hlo).trans
        ((neg_le_abs _).trans (hv.symm.le.trans (e.monotone le_sup_left)))
  obtain ⟨x, hx⟩ := hsolid (v ⊔ w) z hdom
  refine ⟨x, IsLUB.of_image (f := e) e.le_iff_le ?_⟩
  rwa [hx]

section Functions

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A common conull set for the countably many comparisons with one bound. -/
private theorem ae_upper_bound {a : ℕ → α →ₘ[μ] ℝ} {u : α →ₘ[μ] ℝ}
    (hu : u ∈ upperBounds (Set.range a)) :
    ∀ᵐ x ∂μ, ∀ n, a n x ≤ u x :=
  ae_all_iff.mpr fun n => AEEqFun.coeFn_le.mpr (hu ⟨n, rfl⟩)

/-- Countable order completeness of real measurable functions modulo a.e.
equality for any measure, including those which are not sigma-finite. -/
theorem sigmaComplete_aeEqFun (μ : Measure α) :
    IsDedekindSigmaComplete (α →ₘ[μ] ℝ) := by
  rintro a _ ⟨u, hu⟩
  let f (x : α) := ⨆ n, a n x
  have hf : Measurable f := Measurable.iSup fun n => (a n).measurable
  let z : α →ₘ[μ] ℝ := AEEqFun.mk f hf.aestronglyMeasurable
  have hz : (z : α → ℝ) =ᵐ[μ] f := AEEqFun.coeFn_mk f _
  refine ⟨z, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine AEEqFun.coeFn_le.mp ?_
    filter_upwards [hz, ae_upper_bound hu] with x hx hux
    rw [hx]
    have hb : BddAbove (Set.range fun k => a k x) := by
      refine ⟨u x, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hux k
    exact le_ciSup hb n
  · intro v hv
    refine AEEqFun.coeFn_le.mp ?_
    filter_upwards [hz, ae_upper_bound hv] with x hx hvx
    rw [hx]
    exact ciSup_le hvx

private theorem aeOrdered (μ : Measure α) : IsOrderedAddMonoid (α →ₘ[μ] ℝ) where
  add_le_add_left f g h u := by
    refine AEEqFun.coeFn_le.mp ?_
    filter_upwards [AEEqFun.coeFn_le.mpr h, AEEqFun.coeFn_add f u,
      AEEqFun.coeFn_add g u] with x hx hfx hgx
    rw [hfx, hgx]
    exact add_le_add_left hx _

/-- Every ideal of real measurable functions modulo almost everywhere
equality is Dedekind sigma-complete. -/
theorem sigmaComplete_functionIdeal {Y : Type*} [SemilatticeSup Y]
    (e : Y ↪o (α →ₘ[μ] ℝ))
    (hsolid : ∀ (y : Y) (f : α →ₘ[μ] ℝ), |f| ≤ |e y| → ∃ x, e x = f) :
    IsDedekindSigmaComplete Y := by
  let _ := aeOrdered μ
  exact sigmaComplete_of_solid e hsolid (sigmaComplete_aeEqFun μ)

end Functions

/-- Every real sequence ideal, with an arbitrary set of coordinates, is
Dedekind sigma-complete. -/
theorem sigmaComplete_sequenceIdeal {ι Y : Type*} [SemilatticeSup Y]
    (e : Y ↪o (ι → ℝ))
    (hsolid : ∀ (y : Y) (f : ι → ℝ), |f| ≤ |e y| → ∃ x, e x = f) :
    IsDedekindSigmaComplete Y := by
  apply sigmaComplete_of_solid e hsolid
  intro a _ ha
  exact ⟨_, isLUB_ciSup ha⟩

end BL.Q7
