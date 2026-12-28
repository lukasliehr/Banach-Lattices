import Mathlib

/-!
# A compact model for a closed algebra of bounded continuous functions

The compact space is the closure of the simultaneous evaluation map in
a product of compact intervals. Stone–Weierstrass gives the reverse
inclusion for the range of pullback.
-/

open Set BoundedContinuousFunction
noncomputable section

namespace BL.Q5
universe u

variable {Ω : Type u} [TopologicalSpace Ω]

namespace Model

variable (D : Submodule ℝ (Ω →ᵇ ℝ))

abbrev Cube := ∀ f : D, Set.Icc (-‖f.val‖) ‖f.val‖

def point (x : Ω) : Cube D :=
  fun f => ⟨f.val x, abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact f.val.norm_coe_le_norm x)⟩

abbrev Space := ↥(closure (Set.range (point D)))

instance compactSpace : CompactSpace (Space D) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def evaluation : C(Ω, Space D) where
  toFun x := ⟨point D x, subset_closure (mem_range_self _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (f := point D) ?_ _
    exact continuous_pi fun f => f.val.continuous.subtype_mk _

theorem dense_evaluation : DenseRange (evaluation D) := by
  intro x
  apply closure_subtype.mpr
  rw [← Set.range_comp]
  exact x.property

/-- Linear isometry given by restriction to the original set of points. -/
def pull : C(Space D, ℝ) →ₗᵢ[ℝ] (Ω →ᵇ ℝ) where
  toFun f := (BoundedContinuousFunction.mkOfCompact f).compContinuous (evaluation D)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g := (BoundedContinuousFunction.mkOfCompact f).compContinuous (evaluation D)
    change ‖g‖ = ‖f‖
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
        f.norm_coe_le_norm (evaluation D x)
    apply (f.norm_le (norm_nonneg _)).mpr
    intro x
    have hc : IsClosed {k | ‖f k‖ ≤ ‖g‖} := isClosed_le f.continuous.norm continuous_const
    refine closure_minimal ?_ hc (dense_evaluation D x)
    rintro _ ⟨y, rfl⟩
    exact g.norm_coe_le_norm y

@[simp] theorem pull_apply (f : C(Space D, ℝ)) (x : Ω) :
    pull D f x = f (evaluation D x) := rfl

/-- The extension of a member of D is simply the corresponding coordinate. -/
def coordinate (f : D) : C(Space D, ℝ) where
  toFun k := (k.val f).val
  continuous_toFun := continuous_subtype_val.comp
    ((continuous_apply f).comp continuous_subtype_val)

@[simp] theorem pull_coordinate (f : D) : pull D (coordinate D f) = f.val :=
  BoundedContinuousFunction.ext fun _ => rfl

variable (h1 : (1 : Ω →ᵇ ℝ) ∈ D)
variable (hmul : ∀ f ∈ D, ∀ g ∈ D, f * g ∈ D)

/-- The subalgebra consisting of all functions whose pullbacks belong to D. -/
def subalgebra (h1 : (1 : Ω →ᵇ ℝ) ∈ D)
    (hmul : ∀ f ∈ D, ∀ g ∈ D, f * g ∈ D) : Subalgebra ℝ C(Space D, ℝ) where
  carrier := {f | pull D f ∈ D}
  add_mem' := fun {f g} hf hg => by
    change pull D (f + g) ∈ D
    rw [map_add]
    exact D.add_mem hf hg
  zero_mem' := by change pull D 0 ∈ D; rw [map_zero]; exact D.zero_mem
  one_mem' := h1
  mul_mem' := fun {f g} hf hg => hmul (pull D f) hf (pull D g) hg
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    change pull D (c • 1) ∈ D
    rw [map_smul]
    exact D.smul_mem c h1

theorem separates : (subalgebra D h1 hmul).SeparatesPoints := by
  intro x y hxy
  have hn : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  obtain ⟨f, hf⟩ := Function.ne_iff.mp hn
  refine ⟨⇑(coordinate D f), ⟨coordinate D f, ?_, rfl⟩, ?_⟩
  · change pull D (coordinate D f) ∈ D
    rw [pull_coordinate]
    exact f.property
  · exact fun h => hf (Subtype.ext h)

include h1 hmul in
theorem pull_mem (hD : IsClosed (D : Set (Ω →ᵇ ℝ))) (f : C(Space D, ℝ)) :
    pull D f ∈ D := by
  let A := subalgebra D h1 hmul
  have ht : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A (separates D h1 hmul)
  have hc : IsClosed (A : Set C(Space D, ℝ)) := hD.preimage (pull D).continuous
  have hx : f ∈ A.topologicalClosure := by rw [ht]; exact Algebra.mem_top
  change f ∈ (A.topologicalClosure : Set C(Space D, ℝ)) at hx
  rw [Subalgebra.topologicalClosure_coe, hc.closure_eq] at hx
  exact hx

/-- The compact model including the specific isometry. -/
def equiv (hD : IsClosed (D : Set (Ω →ᵇ ℝ))) (h1 : (1 : Ω →ᵇ ℝ) ∈ D)
    (hmul : ∀ f ∈ D, ∀ g ∈ D, f * g ∈ D) : C(Space D, ℝ) ≃ₗᵢ[ℝ] D := by
  let T : C(Space D, ℝ) →ₗᵢ[ℝ] D :=
    ⟨(pull D).toLinearMap.codRestrict D (pull_mem D h1 hmul hD), (pull D).norm_map⟩
  exact LinearIsometryEquiv.ofSurjective T fun f =>
    ⟨coordinate D f, Subtype.ext (pull_coordinate D f)⟩

end Model

/-- Every closed real unital function algebra with the supremum norm
has a compact Hausdorff model. -/
theorem compact (D : Submodule ℝ (Ω →ᵇ ℝ)) (hD : IsClosed (D : Set (Ω →ᵇ ℝ)))
    (h1 : (1 : Ω →ᵇ ℝ) ∈ D) (hmul : ∀ f ∈ D, ∀ g ∈ D, f * g ∈ D) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
      Nonempty (C(K, ℝ) ≃ₗᵢ[ℝ] D) :=
  ⟨Model.Space D, inferInstance, inferInstance, inferInstance, ⟨Model.equiv D hD h1 hmul⟩⟩

end BL.Q5
