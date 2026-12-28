import Lean_Code.Free.WCG

/-! # Dense operator images of weakly compactly generated spaces -/

namespace BL.F1
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_weak_image {K : Set E} (h : IsCompact (toWeakSpace ℝ E '' K))
    (T : E →L[ℝ] F) : IsCompact (toWeakSpace ℝ F '' (T '' K)) := by
  have hc := h.image (WeakSpace.map T).continuous
  rw [Set.image_image] at hc ⊢
  exact hc

/-- A continuous linear operator with dense range preserves weak compact
generation, with the original generating set mapped into the target. -/
theorem WCG.of_denseRange (h : WCG E) (T : E →L[ℝ] F) (hr : DenseRange T) : WCG F := by
  obtain ⟨K,hK,hd⟩ := h
  refine ⟨T '' K, compact_weak_image hK T, ?_⟩
  have hs := hr.dense_image T.continuous hd
  change Dense (((Submodule.span ℝ K).map T.toLinearMap) : Set F) at hs
  rw [Submodule.map_span] at hs
  exact hs

end BL.F1
