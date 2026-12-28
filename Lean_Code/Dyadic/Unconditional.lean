import Lean_Code.Dyadic.Basis
import Lean_Code.Dyadic.Main
import Lean_Code.Dyadic.Z.Bounds
import Lean_Code.Dyadic.Z.Uniform

/-! # Q6. A complemented lattice without an unconditional basis -/

open Finset
namespace BL.Q6
open Q8 Stage

theorem chain : design.Chain := by
  refine chain_of_windows 40 (fun x k c => localMass (power (k+1)) c x.val)
    ?_ ?_ (by norm_num) b_active
  · intro x k c hc
    rw [b_eq x c k hc]
    exact mul_le_mul (factor_mono _ ((Stage.mesh_le _).trans (height_ge _)))
      (localMass_mono (power_pos _) (power_lt _).le (has_power _ x) _)
      (localMass_nn ..) (factor_nn _ (height_pos _).le)
  · intro x k t
    have hh := localMass_chain_twenty (power_ge _) (power_le _) (has_power (k+1) x)
      t (stop k)
    refine le_trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) ?_
    linarith only [power_bound x (k+1) (ordered (Nat.lt_succ_self _))]

theorem embedding_second : Embeds Z :=
  z_embed square regular b_root b_active b_eq global terminal

/-- The excluded bases include arbitrary index types and the formulation
by uniqueness of unconditional expansions, without continuity assumptions
on the coordinate functionals. -/
theorem main.{v} :
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X ∧
    Q6.Embeds X ∧ (∀ (ι : Type v) (u : ι → X), ¬Q6.basis u) ∧
    ∀ ι : Type v, IsEmpty (UnconditionalSchauderBasis ι ℝ X) := by
  obtain ⟨hl,hs,hi,hr,hd⟩ := Q8.solution square regular local_design chain tail
  exact ⟨Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hl,hs,hi,hr,hd,embedding_second,
    fun _ => noBasis hr hl hd, noSchauderBasis hr hl hd⟩

end BL.Q6
