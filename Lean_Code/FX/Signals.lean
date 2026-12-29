import Lean_Code.FX.Action
import Lean_Code.FX.Dual

/-! # A countable family of mobile clopen indicators -/

open Filter Topology Set BL.Q8
noncomputable section
namespace BL.FX
open Borel

private theorem matching (i j : ℕ) :
    ∃ h : D ≃ₜ D, ∀ d : D, (h d).1 ≠ i ↔ d.1 = j := by
  classical
  let S (i : ℕ) := {d : D | d.1 = i}
  have hs (i : ℕ) : Infinite (S i) :=
    Infinite.of_injective (fun n : ℕ => (⟨(i,n),rfl⟩ : S i)) fun _ _ he =>
      congrArg (fun x : S i => x.val.2) he
  have hc (i : ℕ) : Infinite ↥(S i)ᶜ :=
    Infinite.of_injective (fun n : ℕ => (⟨(i+1,n),Nat.succ_ne_self i⟩ : ↥(S i)ᶜ)) fun _ _ he =>
      congrArg (fun x : ↥(S i)ᶜ => x.val.2) he
  obtain ⟨f⟩ := nonempty_equiv_of_countable (α := ↥(S j)) (β := ↥(S i)ᶜ)
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ↥(S j)ᶜ) (β := ↥(S i))
  let p := Equiv.Set.sumCompl (S j)
  let r := Equiv.Set.sumCompl (S i)
  let e := p.symm.trans ((Equiv.sumCongr f g).trans ((Equiv.sumComm _ _).trans r))
  refine ⟨⟨e,continuous_of_discreteTopology,continuous_of_discreteTopology⟩,?_⟩
  intro d
  change (e d).1 ≠ i ↔ d.1 = j
  obtain ⟨x,rfl⟩ := p.surjective d
  unfold e
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases x with
  | inl a => exact iff_of_true (f a).property a.property
  | inr b => exact iff_of_false (not_not.mpr (g b).property) b.property

def swap (i j : ℕ) := (matching i j).choose

theorem swap_iff (i j : ℕ) (d : D) : (swap i j d).1 ≠ i ↔ d.1 = j :=
  (matching i j).choose_spec d

def bit (i n : ℕ) (t : Ω) : ℝ := if (t n).1 = i then 1 else 0

def small (i n : ℕ) : X :=
  X.ofG (mk (bit i n)) (by
    refine ⟨⟨_,?_,rfl⟩,1,?_⟩
    · unfold bit
      exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply n).fst) measurable_const) measurable_const measurable_const
    rw [mk_abs]
    apply mk_le.mpr
    exact Eventually.of_forall fun t => by unfold bit; split <;> simp)

@[simp] theorem small_val (i n) : (small i n).val = mk (bit i n) := rfl

theorem sum_small (s : Finset ℕ) (n) : ‖∑ i ∈ s, small i n‖ ≤ 1 := by
  have he : (∑ i ∈ s, small i n).val = mk (fun t => ∑ i ∈ s, bit i n t) := by
    rw [X.val_sum]
    simp_rw [small_val]
    rw [show (fun t => ∑ i ∈ s, bit i n t) = ∑ i ∈ s, bit i n by ext; simp]
    exact (map_sum (Germ.coeAddHom res) (fun i => bit i n) s).symm
  apply (X.norm_le_mk he).mpr
  apply Eventually.of_forall
  intro t
  simp only [bit,Finset.sum_ite_eq]
  split <;> simp

theorem norm_small (i n) : ‖small i n‖ ≤ 1 := by simpa using sum_small {i} n

def big (i n : ℕ) : X := X.unit - small i n

theorem big_val (i n) : (big i n).val = mk (fun t => 1 - bit i n t) := rfl

theorem norm_big (i n) : ‖big i n‖ ≤ 1 := by
  apply (X.norm_le_mk (big_val i n)).mpr
  exact Eventually.of_forall fun t => by unfold bit; split <;> simp

theorem pull_big (i j n l : ℕ) (hn : n < l) :
    X.pull (tail n (swap i j)) |big i l| = small j l := by
  apply X.ext
  rw [X.pull_mk _ (show (|big i l|).val = mk (fun t => |1 - bit i l t|) from rfl),small_val]
  apply congrArg mk
  ext t
  simp only [Function.comp_apply,bit,tail_apply, if_pos hn]
  by_cases h : (t l).1 = j
  · simp [h,(swap_iff i j _).mpr h]
  · have hh : (swap i j (t l)).1 = i := not_not.mp (mt (swap_iff i j _).mp h)
    simp [h,hh]

theorem sum_pull_big {I : Type} [Fintype I] (ρ : I ↪ ℕ) (i n l : ℕ) (hn : n < l) :
    ‖∑ j, X.pull (tail n (swap i (ρ j))) |big i l|‖ ≤ 1 := by
  simp_rw [pull_big _ _ _ _ hn]
  simpa only [Finset.sum_map] using sum_small (Finset.univ.map ρ) l

def smallZ (i : ℕ) : Bidual X :=
  (WLimit.exists_of_bound (small i) (norm_small i)).choose

theorem small_limit (i) : WLimit (small i) (smallZ i) :=
  (WLimit.exists_of_bound (small i) (norm_small i)).choose_spec

def bigZ (i : ℕ) := incl X X.unit - smallZ i

theorem big_limit (i) : WLimit (big i) (bigZ i) :=
  (WLimit.const X.unit).sub (small_limit i)

theorem sum_smallZ (s : Finset ℕ) : ‖∑ i ∈ s, smallZ i‖ ≤ 1 :=
  (WLimit.sum s small_limit).bound zero_le_one (Eventually.of_forall (sum_small s))

end BL.FX
