import Lean_Code.Approximation.Properties
import Lean_Code.Approximation.Lift
import Lean_Code.Approximation.Aggregate
import Lean_Code.Approximation.Growth
import Lean_Code.Approximation.Codes

/-! # The finite-rank contractions for A1 -/

open Filter Topology MeasureTheory
noncomputable section
namespace BL.A1
open BL.A1.Fourier

/-- Here n denotes the step from coordinate n to n+1. -/
theorem approx_bound (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n) (n : ℕ)
    (x : (model p hp C).X) :
    ‖approx (model p hp C) C n x‖ ≤ scale (model p hp C) n * ‖x‖ := by
  let D := model p hp C
  refine aggregate D n x (approx D C n x) ?_ (model_w p hp C) ?_ ?_ ?_
  · rw [approx_read]
    exact contract C n _
  · intro m hm j
    rw [approx_read]
    exact previous C hm j (D.ι x)
  · intro m hm j
    rw [approx_read]
    exact future C hm j (D.ι x)
  · intro t
    rw [approx_read]
    exact current C n t (D.ι x)

theorem countable_coords : Nonempty (Option RectIndex ≃ ℕ) := by
  let f (n : ℕ) : Option RectIndex :=
    some ⟨n,(⟨⟨0, (Binary.dimension (n+1)).2⟩,false⟩,0)⟩
  have hf : Function.Injective f :=
    fun m n he => (Sigma.mk.inj (Option.some.inj he)).1
  let : Infinite (Option RectIndex) := Infinite.of_injective _ hf
  let : Encodable (Option RectIndex) := Encodable.ofCountable _
  exact ⟨(Denumerable.ofEncodableOfInfinite (Option RectIndex)).eqv⟩

theorem realization (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n) :
    IsLpL2Sublattice p (model p hp C).X := by
  let D := model p hp C
  obtain ⟨e⟩ := countable_coords
  let J : D.X →ₗᵢ[ℝ] D.Ambient := ⟨D.graph.subtype, fun _ => rfl⟩
  exact ⟨Ω, inferInstance, μ, inferInstance, Option RectIndex, e,
    D.exponentFact, J, J.isometry.isClosedEmbedding.isClosed_range, fun x i => rfl⟩

end BL.A1

