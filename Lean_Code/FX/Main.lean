import Lean_Code.FX.Statement
import Lean_Code.FX.Short

/-! # Fremlin X: one lattice with unbounded coordinate projection constants -/

open BL.Q8
noncomputable section
namespace BL.FX

abbrev Factor (n : ℕ) := Ek (n+2) (by omega)

abbrev Total := Bnd Factor

private theorem product_no_retraction : ¬ ∃ P : Bidual (Bnd Factor) →L[ℝ] Bnd Factor, Retr P := by
  rintro ⟨P,hP⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖P‖
  let A := Bnd.ins Factor n
  let B := Bnd.read Factor n
  let Q := B.comp (P.comp (second A))
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact (Bnd.norm_ins n x).le
  have hb : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact x.norm_get n
  have hq : Retr Q := by
    intro x
    unfold Q
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,second_incl,hP _]
    exact Bnd.get_ins n x
  have hle : ‖Q‖ ≤ ‖P‖ :=
    (B.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
      ((P.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
        ((second_norm _).trans ha))))
  have hh := ((constants (n+2) (by omega)).2.2.2.1 Q hq).trans hle
  push_cast at hh
  linarith

theorem main.{v} : BL.Targets.fx.{v} := by
  have h (n : ℕ) := constants (n+2) (by omega)
  have hd : BL.IsDedekindComplete (Bnd Factor) := Bnd.dc fun n => (h n).1
  have hb : Ball (Bnd Factor) := Bnd.ball fun n => (h n).2.1
  have he (n : ℕ) : ∃ e : Factor n, BL.Q3.WeakUnit e ∧ ‖e‖ ≤ 1 := (h n).2.2.1
  choose e hw hn using he
  refine ⟨Bnd Factor,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,hd,⟨_,Bnd.weak_unit e hw hn⟩,
    hb,hb.levi,hb.fatou,product_no_retraction,?_⟩
  intro Z _ _ hZ
  exact product_no_retraction (dual_factor hZ)

end BL.FX
