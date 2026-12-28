import Lean_Code.AM.Assign.Thin
import Lean_Code.AM.Selection.Order

/-!
# Assigning the Q1 patterns

Every admissible row array with its bound is scheduled on a copy of the
entire binary branch space. An arbitrary countable exclusion therefore
leaves available labels. Each path is thinned independently.
-/

open Cardinal Set
noncomputable section

namespace BL.Q1

namespace Assign

open BL.Q5 (Branch)

private theorem data_card (N : ℕ) : #(Data N × Branch) ≤ #Branch := by
  obtain ⟨e, he⟩ := exists_surjective_nat (I N)
  let code (t : Data N × Branch) : (ℕ → ℕ → ℕ → ℝ) × ℝ × Branch :=
    (fun n l i => t.1.m n l (e i), t.1.C, t.2)
  have hc : Function.Injective code := by
    rintro ⟨⟨m, M, _, _, _⟩, ξ⟩ ⟨⟨a, A, _, _, _⟩, η⟩ h
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    have heq : m = a := by
      funext n l i
      obtain ⟨j,rfl⟩ := he i
      exact congrFun (congrFun (congrFun h n) l) j
    subst a
    rfl
  refine (mk_le_of_injective hc).trans_eq ?_
  simp only [mk_prod, lift_id, Q5.Select.branch_card]
  simp only [mk_arrow, lift_id, mk_real, mk_nat, continuum_power_aleph0, continuum_mul_self]

theorem allocate (N : ℕ) :
    ∃ t : Branch → Data N, ∀ a : Data N, ∀ D : Set Branch, D.Countable →
      ∃ ξ ∉ D, t ξ = a := by
  obtain ⟨e⟩ := data_card N
  refine ⟨fun ξ => (Function.invFun e ξ).1, ?_⟩
  intro a D hc
  let f (ξ : Branch) := e (a, ξ)
  have hi : Function.Injective f :=
    fun _ _ h => congrArg Prod.snd (e.injective h)
  have hsmall : #(f ⁻¹' D) < #Branch :=
    (le_aleph0_iff_set_countable.mpr (hc.preimage hi)).trans_lt
      (aleph0_lt_continuum.trans_eq Q5.Select.branch_card.symm)
  obtain ⟨ξ, hξ⟩ := compl_nonempty_of_mk_lt_mk hsmall
  exact ⟨f ξ, hξ, congrArg Prod.fst (Function.leftInverse_invFun e.injective (a,ξ))⟩

def color (r : ℕ → ℕ) (n : ℕ) : Fin 3 :=
  ⟨Function.invFun r n % 3, Nat.mod_lt _ (by decide)⟩

theorem color_recur {r : ℕ → ℕ} (hr : StrictMono r) (i : Fin 3) :
    {n | n ∈ range r ∧ color r n = i}.Infinite := by
  let f (n : ℕ) := 3 * n + i.val
  have hf : StrictMono f := by intro m n h; unfold f; omega
  refine (infinite_range_of_injective (hr.comp hf).injective).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨mem_range_self _, Fin.ext ?_⟩
  change Function.invFun r (r (f n)) % 3 = i.val
  rw [Function.leftInverse_invFun hr.injective]
  unfold f
  omega

end Assign

open Assign

/-- A single assignment works for every nonnegative bounded array and
every countable set of forbidden labels. Both estimates hold everywhere
on the selected support. -/
theorem assign (N : ℕ) (hN : 0 < N) : ∃ P : Patterns N, Assigned P := by
  obtain ⟨t, ht⟩ := allocate N
  choose k hk using fun ξ n => small_pair hN (t ξ) n
  let w (ξ : Q5.Branch) (n l : ℕ) := ∑ i, (t ξ).m n l i
  have hw (ξ : Q5.Branch) (n l : ℕ) : 0 ≤ w ξ n l :=
    Finset.sum_nonneg fun i _ => (t ξ).nonneg n l i
  have he (ξ : Q5.Branch) : 0 < (t ξ).C / N := div_pos (t ξ).pos (by positivity)
  choose r hr hsub hbound using fun ξ => thin ξ (hw ξ) (t ξ).bound (he ξ)
  let P : Patterns N := {
    B ξ := range (r ξ)
    s ξ := color (r ξ)
    k := k
    inter := fun ξ η h => (Q5.Select.path_inter h).subset (inter_subset_inter (hsub ξ) (hsub η))
    recur := fun ξ => color_recur (hr ξ) }
  refine ⟨P, ?_⟩
  intro m C hC hm hc D hD
  let a : Data N := ⟨m,C,hC,hm,hc⟩
  obtain ⟨ξ, hξ, heq⟩ := ht a D hD
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro n _
    have h := hk ξ n
    rw [heq] at h
    exact h
  · intro n hn s hs
    have h := hbound ξ n hn s hs
    unfold w at h
    rw [heq] at h
    exact h

end BL.Q1
