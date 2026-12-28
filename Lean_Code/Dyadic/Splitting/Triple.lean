import Lean_Code.Dyadic.Splitting.Averages
import Lean_Code.Dyadic.Splitting.Arrays

/-! # The uniform bound after truncating each difference separately -/

open Finset
open scoped BL
noncomputable section
namespace BL.Q6.Splitting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : ℕ → X →L[ℝ] X) (C : ℝ)
    (hbound : ∀ t : Finset ℕ, ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → ∀ x : X,
      ‖∑ j ∈ t, e j • A j x‖ ≤ C * ‖x‖)
include hbound

lemma triple_bound (t : Finset ℕ) (e : ℕ → ℝ) (he : ∀ j, |e j| ≤ 1) (x : X) :
    ‖∑ j ∈ t, e j • triple A j x‖ ≤ 3 * C * ‖x‖ := by
  have hp : ‖∑ j ∈ t, e j • prev A j x‖ ≤ C * ‖x‖ := by
    have hz : ∀ i ∈ t, i ∉ Set.range Nat.succ → e i • prev A i x = 0 := by
      intro i _ hi
      cases i with
      | zero => simp [prev]
      | succ i => exact (hi ⟨i,rfl⟩).elim
    rw [← sum_preimage Nat.succ t Nat.succ_injective.injOn _ hz]
    exact hbound _ (fun j => e (j+1)) (fun j => he _) x
  have hn : ‖∑ j ∈ t, e j • A (j+1) x‖ ≤ C * ‖x‖ := by
    have h := hbound (t.image Nat.succ) (fun j => e (j-1)) (fun j => he _) x
    rw [sum_image Nat.succ_injective.injOn] at h
    simpa only [Nat.succ_sub_one] using h
  simp only [triple,_root_.add_apply,smul_add,sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hp (hbound t e he x))) hn).trans_eq (by ring))

lemma adjoint_bound (hC : 0 ≤ C) (t : Finset ℕ) (f : StrongDual ℝ X)
    (e : ℕ → ℝ) (he : ∀ j, |e j| ≤ 1) :
    ‖∑ j ∈ t, e j • f.comp (triple A j)‖ ≤ ‖f‖ * (3 * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  rw [_root_.sum_apply, mul_assoc]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ← map_smul f, ← map_sum f]
  exact f.le_opNorm_of_le (triple_bound A C hbound t e he x)


variable [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Every independently restricted array of differences has the same
uniform bound after synthesis. -/
theorem masked_bound (hC : 0 ≤ C) (t : Finset ℕ) (x : X) (y : ℕ → X)
    (hy : ∀ j ∈ t, |y j| ≤ |A j x|)
    {ι : Type*} [Fintype ι] (v : ι → X) (hd : Pairwise fun i j => DisjointVec (v i) (v j))
    (a : ℕ → ι → ℝ) (ha : ∀ j ∈ t, A j x = ∑ i, a j i • v i) :
    ‖∑ j ∈ t, triple A j (y j)‖ ≤ 12 * C^2 * ‖x‖ := by
  let z := ∑ j ∈ t, triple A j (y j)
  have he (f : StrongDual ℝ X) : f z ≤ 12 * C^2 * ‖x‖ * ‖f‖ := by
    unfold z
    rw [map_sum]
    exact (array_bound t (fun j => A j x) y (fun j => f.comp (triple A j))
      hy v hd a ha (C * ‖x‖) (‖f‖ * (3 * C)) (fun e he => hbound t e he x)
      (adjoint_bound A C hbound hC t f)).trans_eq (by ring)
  apply NormedSpace.norm_le_dual_bound ℝ z (by positivity)
  intro f
  rw [Real.norm_eq_abs]
  exact abs_le'.mpr ⟨he f, by simpa only [_root_.neg_apply, norm_neg] using he (-f)⟩

end BL.Q6.Splitting
end
