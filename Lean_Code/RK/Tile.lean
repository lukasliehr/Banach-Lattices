import Lean_Code.RK.Band
import Lean_Code.AM.Selection.Tree

/-! # A masked array and a family of selected rows -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y
variable {C : Type} {t s : Vertex C} {a b : Path} {x y : Y C}

abbrev Keep := (n : ℕ) → K n → Bool

def allBits : Keep := fun _ _ => true

def tile (t : Vertex C) (a : Path) (f : Keep) : Y C :=
  roll (fun s n i => if s = t ∧ f n i = true then w a n i else 0)
    zero_le_one (fun s n => (Finset.sum_le_sum (fun i _ =>
      show |if s = t ∧ f n i = true then w a n i else 0| ≤ w a n i from by
        split
        · exact (abs_of_nonneg (w_nonneg _ _ _)).le
        · rw [abs_zero]; exact w_nonneg _ _ _)).trans (mass_le _ _))

@[simp] theorem tile_root (t : Vertex C) (a : Path) (f : Keep) (c : C) :
    tile t a f (c,[]) = 0 := rfl

theorem tile_child (t s : Vertex C) (a : Path) (f : Keep) (n) (i : K n) :
    tile t a f (child s n i) = if s = t ∧ f n i = true then w a n i else 0 := rfl

@[simp] theorem tile_here (t : Vertex C) (a : Path) (f : Keep) (n) (i : K n) :
    tile t a f (child t n i) = if f n i = true then w a n i else 0 := by
  simp [tile_child]

@[simp] theorem full_here (t : Vertex C) (a : Path) (n) (i : K n) :
    tile t a allBits (child t n i) = w a n i := by simp [allBits]

theorem tile_strip (t : Vertex C) (a : Path) (f : Keep) : Strip t a (tile t a f) := by
  constructor
  · rw [Y.nonneg]
    intro p
    rcases vertex_cases p with ⟨c,rfl⟩|⟨s,n,i,rfl⟩
    · exact le_rfl
    · rw [tile_child]
      split
      · exact w_nonneg _ _ _
      · exact le_rfl
  · intro p hp
    rcases vertex_cases p with ⟨c,rfl⟩|⟨s,n,i,rfl⟩
    · exact rfl
    · simp only [child_rows,Set.mem_univ,and_true] at hp
      simp [tile_child,hp]
  · intro n i
    rw [tile_here]
    split
    · exact le_rfl
    · exact w_nonneg _ _ _

theorem Strip.le_tile (h : Strip t a x) : x ≤ tile t a allBits := by
  rw [Y.le_def]
  intro p
  by_cases hp : p ∈ rows t Set.univ
  · obtain ⟨n,_,i,rfl⟩ := hp
    rw [full_here]
    exact h.le _ _
  · rw [h.on p hp]
    exact Y.nonneg.mp (tile_strip ..).pos _

theorem proj_tile (j : Fin 2) (t : Vertex Src) (a : Path) (f : Keep) :
    proj j (tile t a f) =
      if t.1 = 0 ∨ t.1 = j.succ then tile (pi t) a f else 0 := by
  ext p
  rcases vertex_cases p with ⟨c,rfl⟩|⟨s,n,i,rfl⟩
  · split <;> rfl
  · by_cases h : t.1 = 0 ∨ t.1 = j.succ <;> simp [h,tile_child,pick_eq_iff]

abbrev Win := ℕ → Finset ℕ

def OneUse (u : Win) : Prop := ∀ k j n, n ∈ u k → n ∈ u j → k = j

def chosen (u : Win) (b : Bits) : Set ℕ :=
  {n | ∃ k ∈ Q5.Select.path b, n ∈ u k}

theorem chosen_finite {u : Win} (hu : OneUse u) {b b' : Bits} (hne : b ≠ b') :
    (chosen u b ∩ chosen u b').Finite := by
  refine ((Q5.Select.path_inter hne).biUnion (fun k _ => (u k).finite_toSet)).subset ?_
  rintro n ⟨⟨k,hk,hkn⟩,j,hj,hjn⟩
  obtain rfl := hu k j n hkn hjn
  exact mem_iUnion₂.mpr ⟨_,⟨hk,hj⟩,hkn⟩

structure Slot (C : Type) where
  t : Vertex C
  parent : Path
  win : Win
  unique : OneUse win
  scores : Scores
  keep : Keep

namespace Slot

variable (r : Slot C) (ξ : Bits)

def path := spawn r.parent (chosen r.win ξ) r.scores ξ
def v := tile r.t (r.path ξ) r.keep
def part (N : ℕ) := tail r.t N (r.v ξ)

theorem strip : Strip r.t (r.path ξ) (r.v ξ) := tile_strip ..
theorem pos : 0 ≤ r.v ξ := (r.strip ξ).pos
theorem part_pos (N) : 0 ≤ r.part ξ N := tail_pos _ _ (r.pos ξ)
theorem part_on (N) : OnRows r.t (r.part ξ N) := (r.strip ξ).on.tail N
theorem part_le (N) : r.part ξ N ≤ r.v ξ := tail_le _ _ (r.pos ξ)
@[simp] theorem part_zero : r.part ξ 0 = r.v ξ := tail_zero _ _
theorem part_diff (N) : r.v ξ - r.part ξ N ∈ raw C := by
  rw [part,tail,sub_sub_cancel]
  exact cut_raw _ _ _

theorem part_anti : Antitone (r.part ξ) := by
  intro m n h
  apply sub_le_sub_left
  apply mask_mono (r.pos ξ)
  rintro p ⟨k,hk,i,rfl⟩
  exact ⟨k,lt_of_lt_of_le hk h,i,rfl⟩

theorem apart (r' : Slot C) (ξ' : Bits) (h : ξ ≠ ξ') : Apart (r.v ξ) (r'.v ξ') :=
  (r.strip ξ).apart (r'.strip ξ') (fun he => h (spawn_inj he).2.2.2)

theorem off (n : ℕ) (hn : n ∉ chosen r.win ξ) (i : K n) :
    r.v ξ (child r.t n i) = 0 := by
  simp [v,path,spawn_zero _ _ _ _ n hn]

theorem part_off (n : ℕ) (hn : n ∉ chosen r.win ξ) (N) (i : K n) :
    r.part ξ N (child r.t n i) = 0 := by
  simp [part,tail_child,r.off ξ n hn]

theorem part_small (n N : ℕ) (hn : n < N) (i : K n) :
    r.part ξ N (child r.t n i) = 0 := by
  simp [part,tail_child,not_le.mpr hn]

theorem part_pw (p : Vertex C) :
    Tendsto (fun n => r.part ξ n p) atTop (𝓝 ((0 : Y C) p)) :=
  tail_limit (r.strip ξ).on p

theorem single_row (F : Finset Bits) :
    ∀ᶠ n in atTop, ∀ b ∈ F, ∀ d ∈ F, b ≠ d → n ∈ chosen r.win b → n ∉ chosen r.win d := by
  refine (eventually_all_finset F).mpr fun b _ => (eventually_all_finset F).mpr fun d _ => ?_
  by_cases h : b = d
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  obtain ⟨N,hN⟩ := (chosen_finite r.unique h).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact fun _ hb hd => hn.not_ge (hN ⟨hb,hd⟩)

theorem part_sum (F : Finset Bits) :
    ∀ᶠ N in atTop, ‖∑ b ∈ F, r.part b N‖ ≤ 1 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (r.single_row F)
  filter_upwards [eventually_ge_atTop k] with N hN
  have ho : OnRows r.t (∑ b ∈ F, r.part b N) := by
    intro p hp
    rw [Y.sum_apply]
    exact sum_eq_zero fun b _ => r.part_on b N p hp
  apply ho.norm zero_le_one
  intro n
  by_cases hn : N ≤ n
  · by_cases he : ∃ b ∈ F, n ∈ chosen r.win b
    · obtain ⟨b,hb,hb'⟩ := he
      have hh (i : K n) : (∑ d ∈ F, r.part d N) (child r.t n i) = r.part b N (child r.t n i) := by
        rw [Y.sum_apply]
        exact sum_eq_single_of_mem b hb fun d hd hne =>
          r.part_off d n (hk n (hN.trans hn) b hb
            d hd hne.symm hb') N i
      simp only [rowSum,hh]
      exact ((r.part b N).row_le _ _).trans ((r.strip b).tail N).norm
    · push Not at he
      have hh (i : K n) : (∑ d ∈ F, r.part d N) (child r.t n i) = 0 := by
        rw [Y.sum_apply]
        exact sum_eq_zero fun d hd => r.part_off d n (he d hd) N i
      simp [rowSum,hh]
  · have hh (i : K n) : (∑ d ∈ F, r.part d N) (child r.t n i) = 0 := by
      rw [Y.sum_apply]
      exact sum_eq_zero fun d _ => r.part_small d n N (lt_of_not_ge hn) i
    simp [rowSum,hh]

def target (r : Slot Src) : Slot Tgt := ⟨pi r.t,r.parent,r.win,r.unique,r.scores,r.keep⟩

theorem proj_v (r : Slot Src) (j : Fin 2) (b : Bits) :
    proj j (r.v b) =
      if r.t.1 = 0 ∨ r.t.1 = j.succ then r.target.v b else 0 := proj_tile ..

end Slot

abbrev Batch (C : Type) := List (Slot C)

namespace Batch

def v (l : Batch C) (b : Bits) := (l.map fun r => r.v b).sum
def part (l : Batch C) (b : Bits) (N : ℕ) := (l.map fun r => r.part b N).sum
def actual (l : Batch C) (b : Bits) (N : ℕ) := lift (part l b N)

variable (l : Batch C) (ξ : Bits)

@[simp] theorem v_nil : v ([] : Batch C) ξ = 0 := rfl
@[simp] theorem v_cons (r : Slot C) : v (r :: l) ξ = r.v ξ + v l ξ := by simp [v]
@[simp] theorem part_nil (N) : part ([] : Batch C) ξ N = 0 := rfl
@[simp] theorem part_cons (r : Slot C) (N) : part (r :: l) ξ N = r.part ξ N + part l ξ N := by simp [part]

theorem pos : 0 ≤ l.v ξ := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih => rw [v_cons]; exact add_nonneg (r.pos ξ) ih

theorem tight : Tight (l.v ξ) := by
  induction l with
  | nil => exact Tight.of_raw (Submodule.zero_mem _)
  | cons r l ih => rw [v_cons]; exact (r.strip ξ).tight.add ih

theorem singular : Apart (l.v ξ) (base C) := by
  induction l with
  | nil => exact Apart.zero _
  | cons r l ih =>
    rw [v_cons]
    exact ((r.strip ξ).singular (spawn_ne _ _ _ _)).add ih

theorem apart (k : Batch C) {b d : Bits} (hne : b ≠ d) : Apart (l.v b) (k.v d) := by
  induction l with
  | nil => exact Apart.zero _
  | cons r l ih =>
    rw [v_cons]
    refine Apart.add (Apart.symm ?_) ih
    clear ih
    induction k with
    | nil => exact Apart.zero _
    | cons s k ih' =>
      rw [v_cons]
      exact (s.apart d r b hne.symm).add ih'

@[simp] theorem part_zero : part l ξ 0 = l.v ξ := by simp [v,part]

theorem part_diff (N) : l.v ξ - part l ξ N ∈ raw C := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [v_cons,part_cons,add_sub_add_comm]
    exact (raw C).add_mem (r.part_diff ξ N) ih

theorem actual_diff (N) : lift (l.v ξ) - actual l ξ N ∈ U C := by
  rw [actual,← map_sub]; exact lift_mem_U (l.part_diff _ _)

theorem part_pos (N) : 0 ≤ part l ξ N := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih => rw [part_cons]; exact add_nonneg (r.part_pos _ _) ih

theorem part_anti : Antitone (part l ξ) := by
  intro m n h
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    rw [part_cons,part_cons]
    exact add_le_add (r.part_anti _ h) ih

theorem part_sum (F : Finset Bits) :
    ∀ᶠ N in atTop, ‖∑ b ∈ F, l.part b N‖ ≤ (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    filter_upwards [r.part_sum F,ih] with N hr hl
    simp only [part_cons, sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_comm (l.length : ℝ) 1]
    exact (norm_add_le ..).trans (add_le_add hr hl)

theorem actual_sum (F : Finset Bits) :
    ∀ᶠ N in atTop, ‖∑ b ∈ F, l.actual b N‖ ≤ 2 * (l.length : ℝ) := by
  filter_upwards [l.part_sum F] with N hN
  simp only [actual,← map_sum]
  exact (lift_norm _).trans (mul_le_mul_of_nonneg_left hN (by norm_num))

theorem member_le {r : Slot C} (h : r ∈ l) : r.v ξ ≤ l.v ξ := by
  induction l with
  | nil => simp at h
  | cons s l ih =>
    rw [v_cons]
    rcases List.mem_cons.mp h with e|h'
    · subst s; exact le_add_of_nonneg_right (Batch.pos _ _)
    · exact (ih h').trans (le_add_of_nonneg_left (s.pos _))

end Batch
end BL.RK
