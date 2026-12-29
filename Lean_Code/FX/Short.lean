import Lean_Code.FX.Null
import Lean_Code.FX.Pairs
import Lean_Code.FX.Signals
import Lean_Code.FX.Levi
import Lean_Code.FX.Constants

/-! # The two changes of variables giving a lower bound of 7/6 -/

open Filter Topology Set BL.Q8
noncomputable section
namespace BL.FX

namespace Pairs
open Borel Rows.Space

/-- The four clopens in the alphabet have first coordinates 0, 1, 2 and ≥ 3. -/
private theorem matchLast : ∃ h : D ≃ₜ D, ∀ d : D, (h d).1 = 2 ↔ d.1 < 3 := by
  classical
  let S := {d : D | d.1 < 3}
  let T := {d : D | d.1 = 2}
  have hs : Infinite S := Infinite.of_injective (fun n : ℕ => (⟨(0,n),by
    change 0 < (3 : ℕ); decide⟩ : S)) fun _ _ he => congrArg (fun x : S => x.val.2) he
  have ht : Infinite T := Infinite.of_injective (fun n : ℕ => (⟨(2,n),rfl⟩ : T))
    fun _ _ he => congrArg (fun x : T => x.val.2) he
  have hsc : Infinite ↥Sᶜ := Infinite.of_injective (fun n : ℕ => (⟨(3,n),by change ¬(3 : ℕ) < 3; decide⟩ : ↥Sᶜ))
    fun _ _ he => congrArg (fun x : ↥Sᶜ => x.val.2) he
  have htc : Infinite ↥Tᶜ := Infinite.of_injective (fun n : ℕ => (⟨(3,n),Nat.succ_ne_self 2⟩ : ↥Tᶜ))
    fun _ _ he => congrArg (fun x : ↥Tᶜ => x.val.2) he
  obtain ⟨f⟩ := nonempty_equiv_of_countable (α := ↥S) (β := ↥T)
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ↥Sᶜ) (β := ↥Tᶜ)
  let p := Equiv.Set.sumCompl S
  let e := p.symm.trans ((Equiv.sumCongr f g).trans (Equiv.Set.sumCompl T))
  refine ⟨⟨e,continuous_of_discreteTopology,continuous_of_discreteTopology⟩,?_⟩
  intro d
  change (e d).1 = 2 ↔ d.1 < 3
  obtain ⟨x,rfl⟩ := p.surjective d
  unfold e
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases x with
  | inl a => exact iff_of_true (f a).property a.property
  | inr b => exact iff_of_false (g b).property b.property

def changes (r : Bool) : D ≃ₜ D := bif r then matchLast.choose else swap 0 1

theorem small_between (i : ℕ) : Between (small i) := by
  intro n
  constructor
  · apply X.le_iff.mpr
    change mk (fun _ => 0) ≤ mk (bit i n)
    exact mk_le.mpr (Eventually.of_forall fun _ => by unfold bit; split <;> simp)
  have h := X.norm_le.mp (norm_small i n)
  rw [one_smul] at h
  exact (le_abs_self _).trans h

def three (n : ℕ) : X := ∑ i ∈ Finset.range 3, small i n

theorem three_between : Between three := by
  intro n
  constructor
  · exact Finset.sum_nonneg fun i _ => (small_between i n).1
  have h := X.norm_le.mp (sum_small (Finset.range 3) n)
  rw [one_smul] at h
  exact (le_abs_self _).trans h

theorem three_pull (n l : ℕ) (hl : n < l) :
    X.pull (tail n (changes true)) (small 2 l) = three l := by
  apply X.ext
  rw [X.pull_mk _ (small_val _ _)]
  have he : (three l).val = mk (fun t => ∑ i ∈ Finset.range 3, bit i l t) := by
    unfold three
    rw [X.val_sum]
    simp_rw [small_val]
    rw [show (fun t => ∑ i ∈ Finset.range 3, bit i l t) = ∑ i ∈ Finset.range 3, bit i l by
      ext; simp]
    exact (map_sum (Germ.coeAddHom res) (fun i => bit i l) _).symm
  rw [he]
  apply congrArg mk
  ext t
  simp only [Function.comp_apply,bit,tail_apply, if_pos hl,changes,cond_true,
    Finset.sum_ite_eq,Finset.mem_range,matchLast.choose_spec]

end Pairs

open Pairs Rows.Space

abbrev Triangle := (rows changes).Space

/-- The explicit triangle has the positive Fatou ball property, yet every
bounded projection fixing the canonical copy has norm at least 7/6. -/
theorem short : BL.IsDedekindComplete Triangle ∧ Ball Triangle ∧
    (∃ P : Bidual Triangle →L[ℝ] Triangle, Retr P ∧ ∀ z, 0 ≤ z → 0 ≤ P z) ∧
    ∀ P : Bidual Triangle →L[ℝ] Triangle, Retr P → (7 : ℝ) / 6 ≤ ‖P‖ := by
  obtain ⟨T,ht,hpos,_⟩ := upper_retr (rows changes)
  refine ⟨dc _,ball _,⟨T,ht,hpos⟩,?_⟩
  intro P hp
  have h₁ := triangle changes P hp false (small_between 0).opposite (small_between 1)
    (big_limit 0) (small_limit 1) (by
      intro n l hl
      have hh := pull_big 0 1 n l hl
      rw [abs_of_nonneg (show 0 ≤ big 0 l from ((small_between 0).opposite l).1)] at hh
      exact hh)
  have h₂ := triangle changes P hp true (small_between 2) three_between (small_limit 2)
    (WLimit.sum (Finset.range 3) small_limit) three_pull
  let L := part P none
  let z := L (smallZ 0) + L (smallZ 1)
  have hu : ‖X.unit - z‖ ≤ 3 * (‖P‖ - 1) := by
    unfold z L
    rw [← sub_sub]
    rw [bigZ,map_sub,part_retr hp none X.unit] at h₁
    exact h₁
  have hv : ‖z‖ ≤ 3 * (‖P‖ - 1) := by
    have hh : L (smallZ 2) - L (∑ i ∈ Finset.range 3, smallZ i) = -z := by
      simp only [z,Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,zero_add,map_add]
      abel
    rw [← norm_neg,← hh]
    exact h₂
  have h := (norm_add_le (X.unit-z) z).trans (add_le_add hu hv)
  rw [sub_add_cancel,X.norm_unit] at h
  linarith

theorem nodual (φ : Triangle →ₗ[ℝ] ℝ) (h : DecreasingTest φ) : φ = 0 :=
  Rows.Space.no_dual φ h

/-- It is enough for a linear functional to send every decreasing net with
infimum zero to a real net tending to zero. This applies in particular to
every order continuous functional, with no positivity assumption. -/
theorem order_continuous_dual_zero (φ : Triangle →ₗ[ℝ] ℝ)
    (h : ∀ (I : Type) [Preorder I] [Nonempty I] [IsDirectedOrder I] (u : I → Triangle),
      Antitone u → IsGLB (Set.range u) 0 → Tendsto (φ ∘ u) atTop (𝓝 0)) :
    φ = 0 := by
  apply nodual
  intro s hs hd hl ε he
  let : Nonempty s := hs.to_subtype
  let : IsCodirectedOrder s := directedOn_iff_isCodirectedOrder.mp hd
  let u : (↥s)ᵒᵈ → Triangle := fun i => (OrderDual.ofDual i).val
  have hr : Set.range u = s := Subtype.range_val
  have hm : Antitone u := fun _ _ hle => hle
  have ht := h _ u hm (by rw [hr]; exact hl)
  obtain ⟨i,hi⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε he)
  refine ⟨u i,(OrderDual.ofDual i).property,?_⟩
  intro b hb hbi
  have hh := hi (OrderDual.toDual (⟨b,hb⟩ : s)) hbi
  rw [dist_zero_right,Real.norm_eq_abs] at hh
  exact hh

end BL.FX
