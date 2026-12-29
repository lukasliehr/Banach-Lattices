import Lean_Code.RK.Defs
import Lean_Code.Free.Upgrade.Majorant

/-! # Countable exceptions and the two-color estimate -/
open Filter Topology Set
noncomputable section
namespace BL.RK

theorem adEx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    (v : Bits → ℕ → E) (hv : ∀ b n, 0 ≤ v b n) (hm : ∀ b, Antitone (v b))
    (M : ℝ) (hM : ∀ s : Finset Bits, ∀ᶠ n in atTop, ‖∑ b ∈ s, v b n‖ ≤ M)
    (f : E →L[ℝ] ℝ) :
    {b | ¬ Tendsto (fun n => f (v b n)) atTop (𝓝 0)}.Countable := by
  obtain ⟨g,hg⟩ := BL.F1.Upgrade.majorant f
  let S (ε : ℝ) := {b | ∀ n, ε ≤ g (v b n)}
  have hfin {ε : ℝ} (he : 0 < ε) : (S ε).Finite := by
    by_contra hinf
    obtain ⟨k,hk⟩ := exists_nat_gt (‖g‖ * M / ε)
    obtain ⟨s,hs,hk'⟩ := Set.Infinite.exists_subset_card_eq hinf k
    obtain ⟨n,hn⟩ := (hM s).exists
    have hu : (k : ℝ) * ε ≤ ‖g‖ * M := by
      rw [← hk', ← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum (g := fun b => g (v b n)) (fun b hb => (hs hb) n)).trans ?_
      rw [← map_sum]
      exact (le_abs_self _).trans ((g.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
    exact hk.not_ge ((le_div_iff₀ he).mpr hu)
  refine (countable_iUnion (fun k : ℕ => (hfin (show 0 < 1 / ((k:ℝ)+1) by positivity)).countable)).mono ?_
  intro b hb
  by_contra hn
  apply hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  have hh : ¬ ∀ n, 1 / ((k:ℝ)+1) ≤ g (v b n) := fun h => hn (mem_iUnion.mpr ⟨k,h⟩)
  push Not at hh
  obtain ⟨n,hn⟩ := hh
  filter_upwards [eventually_ge_atTop n] with m hm'
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (hg _ _ (by rw [abs_of_nonneg (hv b m)]; exact hm b hm')).trans_lt (hn.trans hk)

namespace Coloring

open scoped Classical

variable {γ : Type}

def flip (u : γ) : (γ → Bool) ≃ (γ → Bool) where
  toFun c x := if x = u then !(c x) else c x
  invFun c x := if x = u then !(c x) else c x
  left_inv c := by funext x; by_cases h : x = u <;> simp [h]
  right_inv c := by funext x; by_cases h : x = u <;> simp [h]

theorem quarter [Fintype γ] (u v : γ) (a : ℝ) (h : u = v → a = 0) :
    (∑ _ : γ → Bool, a) =
      ∑ c : γ → Bool, 4 * (if c u = true ∧ c v = false then a else 0) := by
  by_cases he : u = v
  · simp [h he]
  let d (c : γ → Bool) := if c u = true ∧ c v = false then a else 0
  have heq (c : γ → Bool) : a = d c + d (flip u c) + d (flip v c) + d ((flip u).trans (flip v) c) := by
    cases hu : c u <;> cases hv : c v <;> simp [d,flip,he,Ne.symm he,hu,hv]
  calc
    _ = ∑ c, (d c + d (flip u c) + d (flip v c) + d ((flip u).trans (flip v) c)) :=
      Finset.sum_congr rfl fun c _ => heq c
    _ = 4 * ∑ c, d c := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        (flip u).sum_comp d, (flip v).sum_comp d, ((flip u).trans (flip v)).sum_comp d]
      ring
    _ = _ := Finset.mul_sum ..


theorem average {α β : Type} [Fintype γ] [Fintype α] [Fintype β] (p : α → γ) (q : β → γ)
    (w : α → β → ℝ) (hz : ∀ i j, p i = q j → w i j = 0) :
    ∃ c : γ → Bool, (∑ j, ∑ i, w i j) ≤
      4 * (∑ j, ∑ i, if c (p i) = true ∧ c (q j) = false then w i j else 0) := by
  let d (c : γ → Bool) (i : α) (j : β) :=
    if c (p i) = true ∧ c (q j) = false then w i j else 0
  have he : (∑ _ : γ → Bool, ∑ j, ∑ i, w i j) =
      ∑ c : γ → Bool, 4 * (∑ j, ∑ i, d c i j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun c j => ∑ i, 4 * d c i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm,Finset.sum_comm (f := fun c i => 4 * d c i j)]
    exact Finset.sum_congr rfl fun i _ => quarter _ _ _ (hz i j)
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he.le
  exact ⟨c,hc⟩

end Coloring

theorem redBlue {α β γ : Type} [Fintype α] [Fintype β] (p : α → γ) (q : β → γ)
    (w : α → β → ℝ) (hz : ∀ i j, p i = q j → w i j = 0) :
    ∃ c : γ → Bool, (∑ j, ∑ i, w i j) ≤
      4 * (∑ j, ∑ i, if c (p i) = true ∧ c (q j) = false then w i j else 0) := by
  classical
  let S := range p ∪ range q
  let : Fintype S := ((finite_range p).union (finite_range q)).fintype
  let a (i) : S := ⟨p i, Or.inl (mem_range_self i)⟩
  let b (j) : S := ⟨q j, Or.inr (mem_range_self j)⟩
  obtain ⟨c,hc⟩ := Coloring.average a b w fun i j he => hz i j (congrArg Subtype.val he)
  let d (x : γ) := if h : x ∈ S then c ⟨x,h⟩ else false
  have ha (i) : d (p i) = c (a i) := dif_pos (a i).property
  have hb (j) : d (q j) = c (b j) := dif_pos (b j).property
  exact ⟨d,by simpa only [ha,hb] using hc⟩

end BL.RK
