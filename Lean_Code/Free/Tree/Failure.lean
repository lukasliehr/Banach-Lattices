import Lean_Code.Free.Tree.Schur
import Lean_Code.Free.Tree.Coordinates

/-! # Failure of weak compact generation for the tree space -/

namespace BL.F1
open BL.F1.Tree
open Filter Topology
noncomputable section

/-- Only finitely many children of a given prefix admit a large coordinate
on a weakly compact set. -/
theorem finiteLargeChildren {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K))
    (k : ℕ) (u : ∀ i : ℕ, i < k → ℕ) (η : ℝ) (hη : 0 < η) :
    {m : ℕ | ∃ γ : Branch, (∀ i h, γ i = u i h) ∧ γ k = m ∧
      ∃ x ∈ K, η ≤ |d k (coord γ x)|}.Finite := by
  by_contra hinf
  let S := {m : ℕ | ∃ γ : Branch, (∀ i h, γ i = u i h) ∧ γ k = m ∧
      ∃ x ∈ K, η ≤ |d k (coord γ x)|}
  have hS : S.Infinite := hinf
  let m := hS.natEmbedding S
  choose g hgu hgm hbad using (fun j => (m j).property)
  choose x hx hd using hbad
  have hsame (j l i : ℕ) (hi : i < k) : g j i = g l i := by
    rw [hgu j i hi, hgu l i hi]
  have hsep : Function.Injective (fun j => g j k) := by
    intro i j heq
    exact m.injective (Subtype.ext ((hgm i).symm.trans (heq.trans (hgm j))))
  exact uniformL1Tails hK (fun j => (d k).comp (coord (g j))) (2 ^ k)
    (sum_bound k g hsame hsep) x hx hη hd

private theorem quiet_branch {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) :
    ∃ γ : Branch, ∀ k, ∀ x ∈ K, |d k (coord γ x)| < η k := by
  have step (k : ℕ) (u : ∀ i : ℕ, i < k → ℕ) : ∃ m : ℕ, ∀ γ : Branch,
      (∀ i h, γ i = u i h) → γ k = m → ∀ x ∈ K, |d k (coord γ x)| < η k := by
    obtain ⟨m, hm⟩ := (finiteLargeChildren hK k u (η k) (hη k)).exists_notMem
    refine ⟨m, ?_⟩
    intro γ hγ heq x hx
    exact lt_of_not_ge (fun h => hm ⟨γ,hγ,heq,x,hx,h⟩)
  choose next hnext using step
  let γ (k : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) k next
  exact ⟨γ, fun k => hnext k (fun i _ => γ i) γ (fun _ _ => rfl) (Nat.strongRecOn_eq next k)⟩

private lemma cancel_pair {u v r : ℝ} (hr : 0 < r)
    (h₁ : |u + r * v| < r ^ 2) (h₂ : |u - r * v| < r ^ 2) : |v| ≤ r := by
  rw [abs_lt] at h₁ h₂
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hr <;> nlinarith

/-- One branch has a vanishing zeroth coordinate on all of K. -/
theorem Tree.vanishing_branch {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    ∃ γ : Branch, ∀ x ∈ K, coord γ x 0 = 0 := by
  let η (k : ℕ) := ((1/2 : ℝ) ^ (k/2+1)) ^ 2
  obtain ⟨γ, hγ⟩ := quiet_branch hK η (fun k => by unfold η; positivity)
  refine ⟨γ, ?_⟩
  intro x hx
  have hb (n : ℕ) : |coord γ x 0| ≤ (1/2 : ℝ) ^ (n + 1) := by
    have h₁ := hγ (2*n) x hx
    have h₂ := hγ (2*n+1) x hx
    simp only [d_apply, η, show (2*n)/2 = n by omega, show (2*n+1)/2 = n by omega,
      show (2*n)%2 = 0 by omega, show (2*n+1)%2 = 1 by omega, one_ne_zero,
      if_false, if_true, one_mul, neg_mul, ← sub_eq_add_neg] at h₁ h₂
    exact cancel_pair (by positivity) h₁ h₂
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto ht (Eventually.of_forall hb)) (abs_nonneg _))

/-- No weakly compact set has dense linear span in the block space. -/
theorem treeNotWCG : ¬ WCG E := by
  rintro ⟨K,hK,hdense⟩
  obtain ⟨γ, hγ⟩ := Tree.vanishing_branch hK
  let f : E →L[ℝ] ℝ := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0).comp (coord γ)
  have hf : f = 0 := ContinuousLinearMap.ext_on hdense (fun x hx => hγ x hx)
  let v : Block := lp.single 2 0 1
  have he : f (J γ v) = 1 := by
    change coord γ (J γ v) 0 = 1
    rw [coord_J, if_pos rfl]
    exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 1
  rw [hf] at he
  exact zero_ne_one he

end
end BL.F1
