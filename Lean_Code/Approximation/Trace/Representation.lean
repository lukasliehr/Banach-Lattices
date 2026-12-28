import Mathlib

/-!
# Real nuclear representations and uniqueness of the trace

Trace is first defined for a representation. The scalar pairing with a
finite-rank map depends only on the represented operator. A pointwise
approximating net of finite-rank contractions then gives uniqueness.
-/

open Filter Topology

namespace BL.A2

/-- A rank-one expansion with summable products of the two norms. -/
structure Representation (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (ι : Type*) where
  φ : ι → X →L[ℝ] ℝ
  g : ι → X
  cost : Summable (fun i => ‖φ i‖ * ‖g i‖)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι κ : Type*}

namespace Representation

variable (D : Representation X ι)

/-- The scalar trace attached to this expansion. -/
noncomputable def trace : ℝ := ∑' i, D.φ i (D.g i)

/-- The pairing with a bounded operator on the underlying space. -/
noncomputable def pair (S : X →L[ℝ] X) : ℝ := ∑' i, D.φ i (S (D.g i))

theorem summable_trace : Summable (fun i => D.φ i (D.g i)) :=
  D.cost.of_norm_bounded (fun i => (D.φ i).le_opNorm _)

theorem summable_pair (S : X →L[ℝ] X) : Summable (fun i => D.φ i (S (D.g i))) := by
  refine (D.cost.mul_left ‖S‖).of_norm_bounded (fun i => ?_)
  refine ((D.φ i).le_opNorm _).trans ?_
  rw [mul_left_comm ‖S‖]
  exact mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)

@[simp] theorem pair_id : D.pair (ContinuousLinearMap.id ℝ X) = D.trace := rfl

theorem pair_add (S T : X →L[ℝ] X) : D.pair (S + T) = D.pair S + D.pair T := by
  unfold pair
  simp only [add_apply, map_add]
  exact (D.summable_pair S).tsum_add (D.summable_pair T)

theorem pair_sub (S T : X →L[ℝ] X) : D.pair (S - T) = D.pair S - D.pair T := by
  unfold pair
  simp only [sub_apply, map_sub]
  exact (D.summable_pair S).tsum_sub (D.summable_pair T)

theorem pair_sum {α : Type*} (s : Finset α) (S : α → X →L[ℝ] X) :
    D.pair (∑ j ∈ s, S j) = ∑ j ∈ s, D.pair (S j) := by
  unfold pair
  simp only [sum_apply, map_sum]
  exact Summable.tsum_finsetSum (f := fun j i => D.φ i (S j (D.g i)))
    (fun j _ => D.summable_pair (S j))

theorem tendsto_pair {α : Type*} {l : Filter α} {R : α → X →L[ℝ] X}
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x)) :
    Tendsto (fun j => D.pair (R j)) l (𝓝 D.trace) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun j i => D.φ i (R j (D.g i))) (g := fun i => D.φ i (D.g i))
    D.cost (fun i => ((D.φ i).continuous.tendsto _).comp (hpt (D.g i))) ?_
  refine Eventually.of_forall (fun j i => ((D.φ i).le_opNorm _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [one_mul] using (R j).le_of_opNorm_le (hc j) (D.g i)

theorem summable_norm :
    Summable (fun i => ‖(D.φ i).smulRight (D.g i)‖) := by
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using D.cost

variable [CompleteSpace X]

/-- The absolutely convergent sum of rank-one operators, in operator norm. -/
noncomputable def op : X →L[ℝ] X := ∑' i, (D.φ i).smulRight (D.g i)

theorem summable_op : Summable (fun i => (D.φ i).smulRight (D.g i)) :=
  D.summable_norm.of_norm

theorem hasSum_op : HasSum (fun i => (D.φ i).smulRight (D.g i)) D.op :=
  D.summable_op.hasSum

theorem op_apply (x : X) : D.op x = ∑' i, D.φ i x • D.g i :=
  (ContinuousLinearMap.apply ℝ X x).map_tsum D.summable_op

theorem pair_rankOne (f : X →L[ℝ] ℝ) (x : X) :
    D.pair (f.smulRight x) = f (D.op x) := by
  let L : (X →L[ℝ] X) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.apply ℝ X x)
  change D.pair (f.smulRight x) = L (∑' i, (D.φ i).smulRight (D.g i))
  rw [L.map_tsum D.summable_op]
  refine tsum_congr (fun i => ?_)
  change D.φ i (f (D.g i) • x) = f (D.φ i x • D.g i)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end Representation

/-- Decompose a finite-rank continuous operator using coordinates on its range. -/
theorem finite_rank_expansion (S : X →L[ℝ] X)
    (hfin : FiniteDimensional ℝ (LinearMap.range S.toLinearMap)) :
    ∃ (n : ℕ) (f : Fin n → X →L[ℝ] ℝ) (y : Fin n → X), S = ∑ i, (f i).smulRight (y i) := by
  let V := LinearMap.range S.toLinearMap
  let b := Module.finBasis ℝ V
  let f := fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp S.rangeRestrict
  refine ⟨Module.finrank ℝ V, f, fun i => (b i).val, ?_⟩
  ext x
  rw [sum_apply]
  have h := congrArg V.subtype (b.sum_repr (S.rangeRestrict x))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

variable [CompleteSpace X]

/-- A representation with a countable index set, including finite expansions. -/
def nuclear (U : X →L[ℝ] X) : Prop :=
  ∃ (α : Type) (_ : Countable α) (D : Representation X α), D.op = U

/-- A nuclear operator together with a representation-independent trace value. -/
def HasTrace (U : X →L[ℝ] X) (t : ℝ) : Prop :=
  nuclear U ∧ ∀ {α : Type} (D : Representation X α), D.op = U → D.trace = t

theorem pair_finite_rank {D : Representation X ι} {E : Representation X κ} (he : D.op = E.op)
    (S : X →L[ℝ] X) (hfin : FiniteDimensional ℝ (LinearMap.range S.toLinearMap)) :
    D.pair S = E.pair S := by
  obtain ⟨n, f, y, h⟩ := finite_rank_expansion S hfin
  rw [h, D.pair_sum, E.pair_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [D.pair_rankOne, E.pair_rankOne, he]

/-- Nuclear trace is independent of the expansion on a Banach space admitting
a pointwise approximating net of finite-rank contractions. -/
theorem trace_unique {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x))
    {D : Representation X ι} {E : Representation X κ} (he : D.op = E.op) :
    D.trace = E.trace := by
  have h : (fun j => D.pair (R j)) = fun j => E.pair (R j) :=
    funext fun j => pair_finite_rank he _ (hfin j)
  exact tendsto_nhds_unique ((D.tendsto_pair hc hpt).congr' (Eventually.of_forall
    (fun j => congrFun h j))) (E.tendsto_pair hc hpt)

theorem hasTrace_of_contractions {α : Type*} {l : Filter α} [l.NeBot] {R : α → X →L[ℝ] X}
    (hfin : ∀ j, FiniteDimensional ℝ (LinearMap.range (R j).toLinearMap))
    (hc : ∀ j, ‖R j‖ ≤ 1) (hpt : ∀ x, Tendsto (fun j => R j x) l (𝓝 x))
    {β : Type} [Countable β] (D : Representation X β) :
    HasTrace D.op D.trace := by
  refine ⟨⟨β, inferInstance, D, rfl⟩, ?_⟩
  intro γ E h
  exact trace_unique hfin hc hpt h

end BL.A2
