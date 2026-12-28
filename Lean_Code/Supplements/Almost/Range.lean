import Lean_Code.Supplements.Almost.Defs

/-! # The norm on the image of a bounded below linear operator -/

open Finset
noncomputable section

namespace BL.Q1.Almost

variable {U Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Passing to the image of the sampling operator gives an isometric
inclusion. Its retraction norm is the norm of the original projection. -/
theorem of_range [CompleteSpace U] [CompleteSpace Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (a : ℝ) (ha : 0 < a) (T : U →L[ℝ] Y) (R : Y →L[ℝ] U)
    (he : ∀ x, R (T x) = x)
    (hT : ∀ x, ‖T x‖ ≤ Real.sqrt 2 * ‖x‖) (hR : ∀ y, ‖R y‖ ≤ a⁻¹ * ‖y‖)
    (hP : ∀ y, ‖T (R y)‖ ≤ (1+a) * ‖y‖)
    (D : Set U) (hd : Dense D)
    (hc : ∀ s : Finset U, (∀ x ∈ s, x ∈ D) →
      ∃ (ι : Type) (_ : Fintype ι) (V : (ι → ℝ) →ₗ[ℝ] U),
        (∀ b, ‖b‖ ≤ ‖T (V b)‖ ∧ ‖T (V b)‖ ≤ Real.sqrt 2 * ‖b‖) ∧
        ∀ x ∈ s, ∃ b, V b = x) :
    Block a U := by
  classical
  have lower (x : U) : ‖x‖ ≤ a⁻¹ * ‖T x‖ := by simpa only [he] using hR (T x)
  have closed : IsClosed (T.range : Set Y) :=
    (T.antilipschitz_of_bound (K := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩) lower).isClosed_range
      T.uniformContinuous
  let _ : CompleteSpace T.range := closed.completeSpace_coe
  let A : U →L[ℝ] T.range := T.rangeRestrict
  let J := T.range.subtypeL
  let L : T.range →L[ℝ] U := R.comp J
  have left (x : U) : L (A x) = x := he x
  have right (x : T.range) : A (L x) = x := by
    apply Subtype.ext
    change T (R x.val) = x.val
    obtain ⟨z,hz⟩ := x.property
    change T z = x.val at hz
    rw [← hz, he]
  refine ⟨T.range, inferInstance, inferInstance, inferInstance, Y, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    ⟨A, L, A.opNorm_le_bound (Real.sqrt_nonneg _) hT, L.opNorm_le_bound
      (inv_nonneg.mpr ha.le) (fun x => hR x.val), left⟩,
    ⟨J, A.comp R, fun _ => rfl, (A.comp R).opNorm_le_bound
      (add_nonneg zero_le_one ha.le) hP, right⟩⟩
  have surj : Function.Surjective A := fun y => ⟨L y, right y⟩
  refine approximate_of_dense_cubes (surj.denseRange.dense_image A.continuous hd) ?_
  intro s hs
  have hm : ∀ x ∈ s.image L, x ∈ D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := hs y hy
    rwa [left]
  obtain ⟨ι, _, V, hv, hcov⟩ := hc (s.image L) hm
  refine ⟨ι,inferInstance,A.toLinearMap.comp V, hv, ?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := hcov (L x) (Finset.mem_image_of_mem L hx)
  exact ⟨b, by change A (V b) = x; rw [hb,right]⟩

end BL.Q1.Almost
