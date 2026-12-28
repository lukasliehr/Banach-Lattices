import Lean_Code.Approximation.Trace.Positive

/-!
# From drops of finite diagonals to a single nuclear expansion

The index n of a rectangle refers to the transition from partition n to n+1.
Any scalar weight on a rectangle is included in its functional. This lets
the cost hypothesis use exactly the sum of products of norms at each level.
-/

open Filter Topology

namespace BL.A1

open A2

/-- Finite data for the diagonal argument. The initial partition has total
mass one, and the two sides of each rectangle pair to zero. -/
structure Levels (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] where
  cell : ∀ n, I n → X
  integral : ∀ n, I n → X →L[ℝ] ℝ
  left : ∀ n, J n → X
  right : ∀ n, J n → X →L[ℝ] ℝ
  cell_nonneg : ∀ i, 0 ≤ cell 0 i
  left_nonneg : ∀ n j, 0 ≤ left n j
  mass : ∑ i, integral 0 i (cell 0 i) = 1
  disjoint : ∀ n j, right n j (left n j) = 0
  cost : Summable (fun n => ∑ j, ‖right n j‖ * ‖left n j‖)

namespace Levels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
    {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] (D : Levels X I J)

/-- The finite diagonal functional at level n. -/
noncomputable def diagonal (n : ℕ) (S : X →L[ℝ] X) : ℝ :=
  ∑ i, D.integral n i (S (D.cell n i))

/-- The weighted right side of the positive drop estimate. -/
noncomputable def bill (n : ℕ) (S : X →L[ℝ] X) : ℝ :=
  ∑ j, D.right n j (S (D.left n j))

/-- Only compact maps are needed in the limit assumption. -/
def Vanishes : Prop := ∀ S : X →L[ℝ] X, IsCompactOperator S →
  Tendsto (fun n => D.diagonal n S) atTop (𝓝 0)

/-- Only the upper bound on the positive drop is needed. -/
def Drop : Prop := ∀ S : X →L[ℝ] X, Monotone S → ∀ n,
  D.diagonal n S - D.diagonal (n + 1) S ≤ D.bill n S

/-- The rank-one sum from a single partition. -/
noncomputable def partition (n : ℕ) : Representation X (I n) :=
  ⟨D.integral n, D.cell n, (hasSum_fintype _).summable⟩

theorem pair_partition (n : ℕ) (S : X →L[ℝ] X) :
    (D.partition n).pair S = D.diagonal n S := by
  rw [Representation.pair, tsum_fintype]
  rfl

/-- The rank-one sum from all the rectangles, flattened using a sigma type. -/
noncomputable def rectangles : Representation X (Σ n, J n) where
  φ j := D.right j.1 j.2
  g j := D.left j.1 j.2
  cost := by
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype] using D.cost

/-- A2 uses the rectangle sum minus the initial partition. The vectors in
both components are nonnegative, regardless of the signs in the dual. -/
noncomputable def expansion : Representation X ((Σ n, J n) ⊕ I 0) :=
  D.rectangles.difference (D.partition 0)

theorem expansion_nonneg (i) : 0 ≤ D.expansion.g i := by
  rcases i with ⟨n, j⟩ | i
  · exact D.left_nonneg n j
  · exact D.cell_nonneg i

theorem expansion_trace : D.expansion.trace = -1 := by
  have hr : D.rectangles.trace = 0 := by
    unfold Representation.trace
    simp [rectangles, D.disjoint]
  have hc : (D.partition 0).trace = 1 := by
    rw [Representation.trace, tsum_fintype]
    exact D.mass
  rw [expansion, Representation.trace_difference, hr, hc, zero_sub]

theorem summable_bill (S : X →L[ℝ] X) : Summable (fun n => D.bill n S) := by
  have h := (D.rectangles.summable_pair S).sigma
  simpa only [tsum_fintype, bill, rectangles] using h

theorem pair_rectangles (S : X →L[ℝ] X) :
    D.rectangles.pair S = ∑' n, D.bill n S := by
  rw [Representation.pair, (D.rectangles.summable_pair S).tsum_sigma]
  simp only [tsum_fintype]
  rfl

theorem pair_expansion (S : X →L[ℝ] X) :
    D.expansion.pair S = (∑' n, D.bill n S) - D.diagonal 0 S := by
  rw [expansion, Representation.pair_difference, pair_rectangles, pair_partition]

/-- Telescope before passing to the two limits, using the scalar summability
which follows from nuclearity. -/
theorem sum_drop (hv : D.Vanishes) (hd : D.Drop) (S : X →L[ℝ] X)
    (hp : Monotone S) (hk : IsCompactOperator S) :
    D.diagonal 0 S ≤ ∑' n, D.bill n S := by
  have hu (N : ℕ) : D.diagonal 0 S - D.diagonal N S ≤
      ∑ n ∈ Finset.range N, D.bill n S := by
    simpa only [Finset.sum_range_sub' (fun n => D.diagonal n S)] using
      Finset.sum_le_sum (s := Finset.range N) (fun n _ => hd S hp n)
  have hlim := (tendsto_const_nhds (x := D.diagonal 0 S)).sub (hv S hk)
  rw [sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hlim (D.summable_bill S).hasSum.tendsto_sum_nat
    (Eventually.of_forall hu)

theorem expansion_pair_nonneg (hv : D.Vanishes) (hd : D.Drop) (S : X →L[ℝ] X)
    (hp : Monotone S) (hk : IsCompactOperator S) : 0 ≤ D.expansion.pair S := by
  rw [D.pair_expansion]
  exact sub_nonneg.mpr (D.sum_drop hv hd S hp hk)

end Levels
end BL.A1
