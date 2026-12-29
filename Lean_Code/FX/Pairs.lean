import Lean_Code.FX.Average

/-! # The pair estimate and a countable union of triangles -/

open Filter Topology BL.Q8
noncomputable section
namespace BL.FX

@[simp] theorem X.pull_sub (h : Action) (x y : X) :
    X.pull h (x-y) = X.pull h x - X.pull h y := by
  rw [sub_eq_add_neg,sub_eq_add_neg,X.pull_add,X.pull_neg]

namespace Pairs
open Rows.Space

def Between (a : ℕ → X) : Prop := ∀ n, 0 ≤ a n ∧ a n ≤ X.unit

def opposite (a : ℕ → X) (n : ℕ) := X.unit - a n

theorem Between.opposite {a} (h : Between a) : Between (opposite a) :=
  fun n => ⟨sub_nonneg.mpr (h n).2,sub_le_self _ (h n).1⟩

theorem Between.norm {a} (h : Between a) (n) : ‖a n‖ ≤ 1 := by
  rw [X.norm_le,abs_of_nonneg (h n).1,one_smul]
  exact (h n).2

variable {R : Rows Bool} {P : Bidual R.Space →L[ℝ] R.Space}

private theorem side (hP : Retr P) (e : R.G.E) {a b : ℕ → X} {z w : Bidual X}
    (ha : Between a) (hb : Between b) (hz : WLimit a z) (hw : WLimit b w)
    (he : ∀ᶠ n in atTop, X.pull (R.act e false) (a n) = X.pull (R.act e true) (b n)) :
    X.pull (R.act e false) (part P (R.G.atV e false) z) -
      X.pull (R.act e true) (part P (R.G.atV e true) w) ≤ (‖P‖ - 1) • X.unit := by
  let f (i : Bool) : ℕ → X := bif i then opposite b else a
  let u (i : Bool) := bif i then incl X X.unit - w else z
  have hf (i : Bool) : WLimit (f i) (u i) := by
    cases i
    · exact hz
    · exact (WLimit.const X.unit).sub hw
  have hn (i : Bool) (n) : ‖f i n‖ ≤ 1 := by
    cases i
    · exact ha.norm n
    · exact hb.opposite.norm n
  have hu (d : Bool → ℝ) (hd : ∀ i, |d i| = 1) :
      ‖∑ i, d i • second (ins R (R.G.atV e i)) (u i)‖ ≤ 1 := by
    refine (WLimit.sum Finset.univ (fun i =>
      ((hf i).map (ins R (R.G.atV e i))).smul (d i))).bound zero_le_one ?_
    filter_upwards [he] with n he'
    apply signed_test (R := R) e d hd (fun i => f i n) (fun i => hn i n)
    rw [Fintype.sum_bool]
    change ‖X.pull _ |opposite b n| + X.pull _ |a n|‖ ≤ 1
    rw [abs_of_nonneg (ha n).1,abs_of_nonneg (hb.opposite n).1,he']
    simp [opposite]
  have h := X.norm_le.mp (diagonal P e u hu)
  rw [Fintype.sum_bool] at h
  simp only [u,cond_true,cond_false,map_sub,part_retr hP _ X.unit,
    X.pull_sub,X.pull_unit] at h
  rw [sub_smul,one_smul,le_sub_iff_add_le]
  apply le_trans _ h
  exact le_trans (le_of_eq (by abel : _ = X.unit -
    X.pull (R.act e true) (part P (R.G.atV e true) w) +
    X.pull (R.act e false) (part P (R.G.atV e false) z))) (le_abs_self _)

theorem edge (hP : Retr P) (e : R.G.E) {a b : ℕ → X} {z w : Bidual X}
    (ha : Between a) (hb : Between b) (hz : WLimit a z) (hw : WLimit b w)
    (he : ∀ᶠ n in atTop, X.pull (R.act e false) (a n) = X.pull (R.act e true) (b n)) :
    ‖X.pull (R.act e false) (part P (R.G.atV e false) z) -
      X.pull (R.act e true) (part P (R.G.atV e true) w)‖ ≤ ‖P‖ - 1 := by
  rw [X.norm_le,abs_le']
  refine ⟨side hP e ha hb hz hw he,?_⟩
  have h := side hP e ha.opposite hb.opposite ((WLimit.const X.unit).sub hz)
    ((WLimit.const X.unit).sub hw) (by
      filter_upwards [he] with n hen
      simp only [opposite,X.pull_sub,X.pull_unit,hen])
  simp only [map_sub,part_retr hP _ X.unit,X.pull_sub,X.pull_unit] at h
  apply le_trans _ h
  exact le_of_eq (by abel)

inductive Side | first | second | last

abbrev Idx := ℕ × Bool
abbrev Vert := Option (Idx × Bool)

def node (e : Idx × Side) (i : Bool) : Vert :=
  match e.2, i with
  | .first, false => none
  | .first, true => some (e.1,false)
  | .second, false => some (e.1,false)
  | .second, true => some (e.1,true)
  | .last, false => none
  | .last, true => some (e.1,true)

theorem node_inj (e : Idx × Side) : Function.Injective (node e) := by
  rcases e with ⟨a,s⟩
  intro i j
  cases s <;> cases i <;> cases j <;> simp [node]

set_option maxHeartbeats 600000 in
theorem node_unique {a b : Idx × Side} {i j i' j' : Bool} (hne : i ≠ j)
    (h : node a i = node b i') (k : node a j = node b j') : a = b := by
  rcases a with ⟨a,s⟩
  rcases b with ⟨b,t⟩
  cases i <;> cases j <;> first | contradiction | skip
  all_goals
    cases s <;> cases t <;> cases i' <;> cases j' <;> simp_all [node]

def graph : Grid Bool := ⟨Idx × Side, Vert,node,node_inj,node_unique⟩

def rows (h : Bool → D ≃ₜ D) : Rows Bool :=
  ⟨graph,fun e i => match e.2, i with
    | .last, false => tail e.1.1 (h e.1.2)
    | _,_ => Homeomorph.refl Ω⟩

private theorem remove_one (x y : X) (h : D ≃ₜ D) {b : ℝ}
    (hb : ∀ n, ‖X.pull (tail n h) x - y‖ ≤ b) : ‖x - y‖ ≤ b := by
  let v (i : Bool) := bif i then x else -y
  let g (i : Bool) := bif i then h else Homeomorph.refl D
  have he (n) : tail n (Homeomorph.refl D) = Homeomorph.refl Ω := by
    ext t i : 2
    rw [tail_apply,ite_self]
    rfl
  have hu : ∀ n, ‖∑ i, X.pull (tail n (g i)) (v i)‖ ≤ b := by
    intro n
    simpa only [Fintype.sum_bool,g,v,cond_true,cond_false,he,X.pull_refl,sub_eq_add_neg]
      using hb n
  simpa only [Fintype.sum_bool,v,cond_true,cond_false,sub_eq_add_neg] using remove_tail v g hu

theorem triangle (h : Bool → D ≃ₜ D) (P : Bidual (rows h).Space →L[ℝ] (rows h).Space)
    (hP : Retr P) (r : Bool) {a b : ℕ → X} {z w : Bidual X}
    (ha : Between a) (hb : Between b) (hz : WLimit a z) (hw : WLimit b w)
    (he : ∀ n l, n < l → X.pull (tail n (h r)) (a l) = b l) :
    ‖part P none z - part P none w‖ ≤ 3 * (‖P‖ - 1) := by
  apply remove_one _ _ (h r)
  intro n
  let i : Idx := (n,r)
  let A : Vert := some (i,false)
  let B : Vert := some (i,true)
  have h₁ : ‖part P none w - part P A w‖ ≤ ‖P‖ - 1 := by
    have hu := edge hP (i,Side.first) hb hb hw hw (Eventually.of_forall fun _ => rfl)
    change ‖X.pull (Homeomorph.refl Ω) (part P none w) -
      X.pull (Homeomorph.refl Ω) (part P A w)‖ ≤ _ at hu
    simpa only [X.pull_refl] using hu
  have h₂ : ‖part P A w - part P B w‖ ≤ ‖P‖ - 1 := by
    have hu := edge hP (i,Side.second) hb hb hw hw (Eventually.of_forall fun _ => rfl)
    change ‖X.pull (Homeomorph.refl Ω) (part P A w) -
      X.pull (Homeomorph.refl Ω) (part P B w)‖ ≤ _ at hu
    simpa only [X.pull_refl] using hu
  have h₃ : ‖X.pull (tail n (h r)) (part P none z) - part P B w‖ ≤ ‖P‖ - 1 := by
    have hu := edge hP (i,Side.last) ha hb hz hw (by
      filter_upwards [eventually_gt_atTop n] with l hl
      change X.pull (tail n (h r)) (a l) = X.pull (Homeomorph.refl Ω) (b l)
      rw [X.pull_refl,he n l hl])
    change ‖X.pull (tail n (h r)) (part P none z) -
      X.pull (Homeomorph.refl Ω) (part P B w)‖ ≤ _ at hu
    simpa only [X.pull_refl] using hu
  have hh := norm_sub_le_of_le h₃ ((norm_add_le ..).trans (add_le_add h₁ h₂))
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hh
  linarith

end Pairs
end BL.FX
