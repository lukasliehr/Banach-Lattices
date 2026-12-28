import Lean_Code.AM.Sum.Maps

/-! # Controlled factorizations pass to the c₀ sum -/

namespace BL.Q1

theorem sumFactor (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℝ (E n)] (h : ∀ n, Factors (E n)) : Factors (C0 E) := by
  unfold Factors at h
  choose Y group linear complete lattice order pos solid hc using h
  exact ⟨C0 Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, C0.controlled E Y hc⟩

end BL.Q1
