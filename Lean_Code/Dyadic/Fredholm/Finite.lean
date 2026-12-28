import Lean_Code.Dyadic.Fredholm.Sums

/-! # Index of an arbitrary finite direct sum of real Banach spaces -/

open Module ContinuousLinearMap
noncomputable section

namespace BL.Q3

variable {ι : Type*} [Fintype ι] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

private def piKer (A : ∀ i, E i →L[ℝ] F i) :
    (piMap A).ker ≃ₗ[ℝ] (∀ i, (A i).ker) where
  toFun x i := ⟨x.val i,congrFun (show piMap A x.val = 0 from x.property) i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite_direct_sum [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (A : ∀ i, E i →L[ℝ] F i) (ha : ∀ i, (A i).IsFredholm) :
    (piMap A).IsFredholm ∧ fredholmIndex (piMap A) = ∑ i, fredholmIndex (A i) := by
  classical
  let _ : ∀ i, FiniteDimensional ℝ (A i).ker := fun i => (ha i).finite_ker
  let _ : ∀ i, FiniteDimensional ℝ (F i ⧸ (A i).range) := fun i => (ha i).finite_coker
  have hr : (piMap A).range = Submodule.pi Set.univ (fun i => (A i).range) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩ i _
      exact ⟨z i,rfl⟩
    · intro hx
      choose z hz using fun i => hx i (Set.mem_univ _)
      exact ⟨z,funext hz⟩
  let e := (Submodule.quotEquivOfEq _ _ hr).trans
    (Submodule.quotientPi (fun i => (A i).range))
  constructor
  · refine (fredholm_iff _).mpr ⟨⟨(piKer A).symm.finiteDimensional,?_⟩,
      e.symm.finiteDimensional⟩
    rw [hr]
    exact isClosed_set_pi (fun i _ => (ha i).isClosed_range)
  · unfold fredholmIndex
    rw [(piKer A).finrank_eq,e.finrank_eq,finrank_pi_fintype,finrank_pi_fintype,
      Nat.cast_sum,Nat.cast_sum,Finset.sum_sub_distrib]

end BL.Q3
