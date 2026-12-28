import Lean_Code.AM.Selection
import Lean_Code.AM.Projection
import Lean_Code.AM.Obstruction

/-! # Q5. A complemented AM-space which is not a continuous function space -/

namespace BL.Q5

/-- The excluded isomorphisms are allowed to change the order and norm. -/
theorem main.{w} :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      IsAMSpace X ∧
      (∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
        IsComplementedIn X C(K, ℝ)) ∧
      ∀ (L : Type w) [TopologicalSpace L] [CompactSpace L] [T2Space L],
        ¬ Nonempty (X ≃L[ℝ] C(L, ℝ)) := by
  obtain ⟨P,hP⟩ := system v norm_v_le
  refine ⟨X P v, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isAM P v, projection P, ?_⟩
  rintro L _ _ _ ⟨T⟩
  exact no_continuous_model P hP T

end BL.Q5

