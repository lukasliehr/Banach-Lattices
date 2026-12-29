import Lean_Code.AB.Lower
import Lean_Code.AB.Upper
import Lean_Code.AB.Plateau

/-!
# Exact one-step formula and optimal constants

Both the directed-family and sequence versions use real suprema.
The use of ranges allows arbitrary universes for the underlying nets.
-/

open Filter Topology Set

noncomputable section

namespace BL.AB

def values (sequences : Prop) (r : Gauge) (f : E) : Set ℝ :=
  {M | ∃ A : Set E, A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧ (∀ a ∈ A, 0 ≤ a) ∧
    IsLUB A |f| ∧ (sequences → ∃ u : ℕ → E, Monotone u ∧ A = range u) ∧
    IsLUB (r '' A) M}

variable {L : ℝ} (hL : 1 < L)

include hL

theorem step (sequences : Prop) (j : ℕ) (f : E) :
    IsGLB (values sequences (globalNorm L j) f) (globalNorm L (j+1) f) := by
  constructor
  · rintro M ⟨A, hA, hd, hp, hl, _, hM⟩
    rw [← (stage_norm hL (j+1)).abs_eq f]
    exact lower hL j hA hd hp hl fun a ha => hM.1 (mem_image_of_mem _ ha)
  intro b hb
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hm, hp, hl, hu⟩ := upper hL j f hε
  have hbound : globalNorm L (j+1) f + ε ∈ upperBounds (globalNorm L j '' range u) := by
    rintro _ ⟨_, ⟨i,rfl⟩, rfl⟩
    exact hu i
  have hs := isLUB_csSup ((range_nonempty u).image (globalNorm L j)) ⟨_, hbound⟩
  apply le_trans _ (hs.2 hbound)
  apply hb
  refine ⟨range u, range_nonempty _, directedOn_range.mpr hm.directed_le, ?_, hl,
    fun _ => ⟨u, hm, rfl⟩, hs⟩
  rintro _ ⟨i,rfl⟩
  exact hp i

theorem domination (j : ℕ) {r : Gauge} (hr : LatticeNorm r) {K : ℝ} (hk : Seq r K)
    {C : ℝ} (hc : 0 < C) (h : ∀ f, r f ≤ C * globalNorm L j f) (f : E) :
    r f ≤ K * C * globalNorm L (j+1) f := by
  have hpos := mul_pos (zero_lt_one.trans_le hk.1) hc
  rw [← div_le_iff₀' hpos]
  apply (step hL True j f).2
  rintro M ⟨A, _, _, hp, hl, hseq, hs⟩
  obtain ⟨u, hm, rfl⟩ := hseq trivial
  rw [div_le_iff₀' hpos, mul_assoc, ← hr.abs_eq f]
  apply hk.2 u _ hm (fun i => hp _ (mem_range_self i)) hl
  intro i
  exact (h (u i)).trans (mul_le_mul_of_nonneg_left
    (hs.1 (mem_image_of_mem _ (mem_range_self i))) hc.le)

theorem optimal (j : ℕ) {K : ℝ} (hk : Seq (globalNorm L j) K) : L ≤ K := by
  let n : Level := ⟨j+1, Nat.succ_pos j⟩
  have h := domination hL j (stage_norm hL j) hk zero_lt_one
    (fun f => le_of_eq (one_mul _).symm) (bump n)
  rw [bump_stage hL, bump_stage hL, mul_one, min_eq_right (show j ≤ n.val from Nat.le_succ j),
    min_eq_right (show j+1 ≤ n.val from le_rfl), ← D_succ hL j] at h
  exact le_of_mul_le_mul_right h (D_pos hL _)

theorem greatest {r : Gauge} (hr : LatticeNorm r) (hk : Seq r 1)
    {C : ℝ} (hc : 0 < C) (h : ∀ f, r f ≤ C * globalNorm L 0 f) (f : E) :
    r f ≤ C * minorant L f := by
  have hd (j : ℕ) : ∀ g, r g ≤ C * globalNorm L j g := by
    induction j with
    | zero => exact h
    | succ j ih =>
      intro g
      simpa only [one_mul] using domination hL j hr hk hc ih g
  exact ge_of_tendsto ((stage_tendsto hL f).const_mul C) (Eventually.of_forall fun j => hd j f)

theorem noEquivalent :
    ¬ ∃ (r : Gauge) (a b : ℝ), LatticeNorm r ∧ Seq r 1 ∧ 0 < a ∧ 0 < b ∧
      ∀ f, a * globalNorm L 0 f ≤ r f ∧ r f ≤ b * globalNorm L 0 f := by
  rintro ⟨r,a,b,hr,hk,ha,hb,h⟩
  obtain ⟨i, hi, hlt⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((D_tendsto hL).eventually (gt_mem_nhds (div_pos ha hb)))).exists
  let n : Level := ⟨i,hi⟩
  have he := ((h (bump n)).1).trans
    (greatest hL hr hk hb (fun f => (h f).2) (bump n))
  rw [bump_stage hL, min_eq_right (Nat.zero_le _), D_zero, mul_one, bump_minorant hL] at he
  exact ((lt_div_iff₀' hb).mp hlt).not_ge he

end BL.AB
