import Lean_Code.Dyadic.Inessential.Combo
import Lean_Code.Dyadic.Fredholm

/-! # The test class is inessential when it kills weakly null coordinates -/

open Filter Topology TopologicalSpace
noncomputable section
namespace BL.Q3
open BL.Q8 BL.Q8.Transfer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The extra weak-null property needed to obtain an index-zero perturbation. -/
def WeakTest (P : Profile X) : Prop :=
  ∀ T : X →L[ℝ] X, K P T → ∀ x : ℕ → X,
    (∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) →
    (∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0)) → CoordNull P (T ∘ x)

private theorem test_approx (P : Profile X) (A : X →L[ℝ] X)
    (x : ℕ → X) (hx : ∀ i, ‖x i‖ = 1) (hn : CoordNull P x)
    (hA : ∀ i, ‖A (x i)‖ < (1/2:ℝ)^i) :
    ∃ z, TestSeq P z ∧ (∀ n, 1/4 ≤ ‖z n‖) ∧ Tendsto (fun n => ‖A (z n)‖) atTop (𝓝 0) := by
  obtain ⟨g,F,G,hg,ho,hF,_⟩ := select_pair P x x _ _ hn hn
    (smallOutside_univ P x) (smallOutside_univ P x) zero_lt_one zero_lt_one
  have hoF : Ordered F := fun i j h c hc d hd =>
    ho i j h c (Finset.mem_union_left _ hc) d (Finset.mem_union_left _ hd)
  have he : ∀ i, Omitted P ((x ∘ g) i) (F i) (budget 1 i) := fun i => (hF i).2
  have ht := tracks P (x ∘ g) F zero_lt_one (B := 1)
    (fun i => ⟨(hx (g i)).ge,(hx (g i)).le⟩) hoF he
  exact Select.approximate P (x ∘ g) F A hoF he ht (fun i =>
    (hA (g i)).le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg.id_le i)))

variable [CompleteSpace X] [SeparableSpace (StrongDual ℝ X)]

theorem upper_of_weakTest {P : Profile X} (hP : WeakTest P)
    {T : X →L[ℝ] X} (hT : K P T) :
    UpperSemiFredholm (ContinuousLinearMap.id ℝ X + T) := by
  let A := ContinuousLinearMap.id ℝ X + T
  by_contra hn
  obtain ⟨x,hx,hw,hA⟩ := not_upper_sequence A hn
  have ht := hP T hT x ⟨1,fun i => (hx i).le⟩ hw
  have hcoord : CoordNull P x := by
    intro c
    have hu := (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2).add (ht c))
    rw [mul_zero,add_zero] at hu
    refine squeeze_zero (fun n => P.nonneg _ _) ?_ hu
    intro i
    have he := P.add (A (x i)) (-(T (x i))) c
    rw [P.neg, show A (x i) + -(T (x i)) = x i from add_neg_cancel_right _ _] at he
    exact he.trans (add_le_add ((Select.scalar_le ..).trans
      (mul_le_mul_of_nonneg_left (hA i).le (by norm_num))) le_rfl)
  obtain ⟨z,hz,hlo,hlim⟩ := test_approx P A x hx hcoord hA
  have hl := hlim.add (hT z hz)
  rw [zero_add] at hl
  have he : (1:ℝ)/4 ≤ 0 := by
    apply ge_of_tendsto hl
    exact Eventually.of_forall fun i => (hlo i).trans
      ((le_of_eq (congrArg norm (add_sub_cancel_right (z i) (T (z i)))).symm).trans
        (norm_sub_le _ _))
  norm_num at he

theorem inessential {P : Profile X} (hP : WeakTest P) : Inessential (K P) where
  add := K.add
  neg := K.neg
  left := fun A {_} h => K.left A h
  perturb := by
    intro T hT
    apply index_zero_of_line
    intro t
    apply upper_of_weakTest hP
    have h := K.left (t • ContinuousLinearMap.id ℝ X) hT
    have he : (t • ContinuousLinearMap.id ℝ X).comp T = t • T := by ext; rfl
    rwa [he] at h

end BL.Q3
end
