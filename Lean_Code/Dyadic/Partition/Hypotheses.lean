import Lean_Code.Dyadic.Partition.Cut
import Lean_Code.Dyadic.Reflexive.Defs
import Lean_Code.Dyadic.Transfer.Defs

/-! # The cut hypotheses and uniform tails on disjoint sequences -/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every fixed vector has absolutely continuous norm under restriction. -/
def SmallCuts (V : X →L[ℝ] RealLp 1) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ A : Set I, ∀ hA : MeasurableSet A, volume.real A < δ →
      ∀ y : X, V y = cut hA (V x) → ‖y‖ < ε

/-- Cut separation only uses initial intervals and their complements. -/
def CutSeparated (V : X →L[ℝ] RealLp 1) : Prop :=
  ∀ (u v : ℕ → X) (t : ℕ → I), Semi u → Semi v →
    Tendsto (fun n => ‖V (u n)‖) atTop (𝓝 0) →
    Tendsto (fun n => ‖V (v n)‖) atTop (𝓝 0) →
    (∀ n, cut (measurableSet_Iic (a := t n)) (V (u n)) = V (u n)) →
    (∀ n, cut (measurableSet_Iic (a := t n)) (V (v n)) = 0) →
    ¬ (Compare u v ∧ Compare v u)

variable [Lattice X]

def DisjointNull (V : X →L[ℝ] RealLp 1) : Prop :=
  ∀ x : ℕ → X, (∀ i, ‖x i‖ = 1) → Pairwise (fun i j => DisjointVec (x i) (x j)) →
    Tendsto (fun n => ‖V (x n)‖) atTop (𝓝 0)

variable [IsOrderedAddMonoid X]

omit [NormedSpace ℝ X] in
theorem disjoint_sum_le {ι : Type*} (x : ι → X) (hx : ∀ i, 0 ≤ x i)
    (hd : Pairwise (fun i j => DisjointVec (x i) (x j))) {w : X}
    (hw : 0 ≤ w) (hle : ∀ i, x i ≤ w) (s : Finset ι) : ∑ i ∈ s, x i ≤ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : x i ⊓ (∑ j ∈ s, x j) = 0 :=
      (DisjointVec.of_nonneg (hx i) (Finset.sum_nonneg fun j _ => hx j)).mp
        (DisjointVec.sum_right _ _ fun j hj => hd (by rintro rfl; exact hi hj))
    rw [← inf_add_sup, he, zero_add]
    exact sup_le (hle i) ih

variable [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Uniform tails imply L¹ decay on normalized disjoint vectors. This uses
only positivity of w and the identity for the scalar functional. -/
theorem disjoint_null_of_tail (V : X →L[ℝ] RealLp 1) {w : X} {φ : Dual X}
    (hw : 0 ≤ w) (hφ : ∀ x, φ |x| = ‖V x‖) (ht : UniformTail w φ) :
    DisjointNull V := by
  have hm : Monotone φ := by
    intro x y he
    rw [← sub_nonneg, ← map_sub]
    have h := hφ (y-x)
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    exact (norm_nonneg _).trans_eq h.symm
  intro x hx hd
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨M, hM, hb⟩ := ht _ (half_pos hε)
  let z := fun i => |x i| ⊓ M • w
  have hpos (i) : 0 ≤ z i := le_inf (abs_nonneg _) (smul_nonneg hM hw)
  have hle (i) : |z i| ≤ |x i| := (abs_of_nonneg (hpos i)).le.trans inf_le_left
  have hdis : Pairwise (fun i j => DisjointVec (z i) (z j)) :=
    fun i j h => ((hd h).mono_left (hle i)).mono_right (hle j)
  have hs : Summable (fun i => φ (z i)) := by
    apply summable_of_sum_le (c := φ (M • w))
    · exact fun i => (map_zero φ).symm.le.trans (hm (hpos i))
    · intro s
      rw [← map_sum]
      exact hm (disjoint_sum_le z hpos hdis (smul_nonneg hM hw) (fun _ => inf_le_right) s)
  filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const (half_pos hε)] with i hi
  have hu := hb |x i| (abs_nonneg _) (by rw [norm_abs_eq_norm, hx])
  have he : φ (z i) = ‖V (x i)‖ - φ ((|x i| - M • w)⁺) := by
    rw [show z i = _ from inf_eq_sub_posPart_sub _ _, map_sub, hφ]
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  linarith

end BL.Q8
