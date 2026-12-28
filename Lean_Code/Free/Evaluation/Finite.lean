import Lean_Code.Free.Evaluation.Defs
import Lean_Code.Free.Evaluation.Split

/-! # The finite scalar evaluation estimate for a free lattice -/

noncomputable section
namespace BL.F1
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]

local notation "L" => PiLp 1 (fun _ : ι => ℝ)

local instance : Lattice L := (WithLp.equiv 1 (ι → ℝ)).lattice

local instance : IsOrderedAddMonoid L where
  add_le_add_left _ _ h _ i := add_le_add_left (h i) _
  add_le_add_right _ _ h _ i := add_le_add_right (h i) _

local instance : PosSMulMono ℝ L where
  smul_le_smul_of_nonneg_left _ ha _ _ h i := smul_le_smul_of_nonneg_left (h i) ha

local instance : HasSolidNorm L where
  solid := by
    intro a b hab
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs]
    exact Finset.sum_le_sum fun i _ => hab i

/-- Extending a finite family of functionals as a single map to an ℓ¹ sum
preserves the bound on their absolute sums. -/
theorem finite_evaluation (u : ι → E →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ x, ∑ i, |u i x| ≤ C * ‖x‖) (z : Free.{u,u} E) :
    ∑ i, |evalAt (u i) z| ≤ C * ‖z‖ := by
  let A : E →ₗ[ℝ] L := {
    toFun x := WithLp.toLp 1 (fun i => u i x)
    map_add' x y := by
      exact congrArg (WithLp.toLp 1) (funext fun i => map_add (u i) x y)
    map_smul' c x := by
      exact congrArg (WithLp.toLp 1) (funext fun i => map_smul (u i) c x) }
  have hb (x : E) : ‖A x‖ ≤ C * ‖x‖ := by
    rw [PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs]
    exact hu x
  let T := A.mkContinuous C hb
  obtain ⟨U, ha, he, hn, _⟩ := (free E).2 L T
  have heval (i : ι) : evalAt (u i) = (PiLp.proj 1 (fun _ : ι => ℝ) i).comp U := by
    refine BL.F1.hom_ext (evalAt_abs _) ?_ ?_
    · intro w
      rw [ContinuousLinearMap.comp_apply, ha]
      rfl
    · intro x
      rw [evalAt_delta, ContinuousLinearMap.comp_apply, he]
      rfl
  have hn' : ‖U‖ ≤ C := hn.trans_le (A.mkContinuous_norm_le hC hb)
  have h := U.le_of_opNorm_le hn' z
  rw [PiLp.norm_eq_of_L1] at h
  simp only [Real.norm_eq_abs] at h
  simp_rw [heval]
  exact h

end BL.F1
