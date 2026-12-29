import Lean_Code.RK.Arrays.Lines
import Lean_Code.RK.Schedule

/-! # Countable descriptions of arrays and selection on a row -/

open Filter Topology Finset Cardinal
open scoped Classical
noncomputable section
namespace BL.RK

abbrev Scores := (n : ℕ) → K n → ℝ
abbrev Letter := Set ℕ × Scores × Bits
abbrev Path := List Letter

def rootPath : Path := []
def spawn (a : Path) (S : Set ℕ) (c : Scores) (b : Bits) : Path := (S,c,b) :: a
def level (a : Path) := a.length

@[simp] theorem level_root : level rootPath = 0 := rfl
@[simp] theorem level_spawn (a : Path) (S : Set ℕ) (c : Scores) (b : Bits) :
    level (spawn a S c b) = level a + 1 := rfl

theorem spawn_ne (a : Path) (S : Set ℕ) (c : Scores) (b : Bits) :
    spawn a S c b ≠ rootPath := List.cons_ne_nil _ _

theorem spawn_inj {a a' : Path} {S S' : Set ℕ} {c c' : Scores} {b b' : Bits}
    (e : spawn a S c b = spawn a' S' c' b') :
    a = a' ∧ S = S' ∧ c = c' ∧ b = b' := by
  simp only [spawn,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨e.2,e.1⟩

theorem scores_card : #Scores ≤ 𝔠 := by
  let f (c : Scores) (i : Edge) := c i.1 i.2
  have hf : Function.Injective f := by
    intro x y he
    exact funext fun n => funext fun i => congrFun he ⟨n,i⟩
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_real]
  exact (power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0

theorem letter_card : #Letter ≤ 𝔠 := by
  simp only [Letter,mk_prod,lift_id,mk_set_nat,bits_card]
  exact (mul_le_mul' le_rfl ((mul_le_mul' scores_card le_rfl).trans_eq continuum_mul_self)).trans_eq
    continuum_mul_self

theorem path_card : #Path ≤ 𝔠 := by
  rw [Path,mk_list_eq_max]
  exact max_le aleph0_lt_continuum.le letter_card

def label : Letter ↪ Bits :=
  Classical.choice (show Nonempty (Letter ↪ Bits) from letter_card.trans_eq bits_card.symm)

def slope (l : Letter) (m n : ℕ) : Fin (4^(n-m)) → Bool := fun i => label l i.val

theorem slope_ne {l l' : Letter} (h : l ≠ l') (m : ℕ) :
    ∀ᶠ n in atTop, slope l m n ≠ slope l' m n := by
  have he := label.injective.ne h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  filter_upwards [eventually_ge_atTop (m+i)] with n hn
  have hlt : i < 4^(n-m) := (show i ≤ n-m by omega).trans_lt
    (Nat.lt_pow_self (by decide : 1 < 4))
  exact fun hs => hi (congrFun hs ⟨i,hlt⟩)

theorem P_next (n : ℕ) : P (n+1) = P n ^ 4 := by
  unfold P
  rw [pow_succ 4 n, pow_mul]

theorem P_positive (n : ℕ) : 0 < P n := by unfold P; positivity

theorem P_strict : StrictMono P := fun _ _ h => Nat.pow_lt_pow_right (by decide)
  (Nat.pow_lt_pow_right (by decide) h)

def shrink (n m : ℕ) (s : Finset (K n)) (l : Letter) : Finset (K n) :=
  if h : n ∈ l.1 ∧ m ≤ n ∧ s.card = (2^(4^(n-m)))^4 then
    (selector s (4^(n-m)) (by positivity) h.2.2).pick (slope l m n) (l.2.1 n)
  else ∅

def support : Path → (n : ℕ) → Finset (K n)
  | [], _ => univ
  | l :: a, n => shrink n (level a) (support a n) l



theorem support_sub (l : Letter) (a : Path) (n : ℕ) :
    support (l::a) n ⊆ support a n := by
  rw [support,shrink]
  split
  · exact Selector.subset ..
  · exact empty_subset _

theorem support_size (a : Path) (n : ℕ) (h : support a n ≠ ∅) :
    (support a n).card = P (n+1-level a) := by
  cases a with
  | nil => simp [support,level,K]
  | cons l a =>
    rw [support,shrink] at h ⊢
    split at h
    · next H =>
      rw [dif_pos H,Selector.card]
      change P (n-level a) = P (n+1-(level a+1))
      rw [Nat.add_sub_add_right]
    · exact (h rfl).elim

theorem support_parent {a : Path} {n : ℕ} (h : support a n ≠ ∅) (hn : level a ≤ n) :
    (support a n).card = (2^(4^(n-level a)))^4 := by
  rw [support_size _ _ h, show n+1-level a = n-level a+1 by omega, P_next]
  rfl

theorem same_level {a b : Path} (he : level a = level b) (hne : a ≠ b) :
    ∀ᶠ n in atTop, (support a n ∩ support b n).card ≤ 1 := by
  induction a generalizing b with
  | nil =>
    cases b
    · exact (hne rfl).elim
    · simp [level] at he
  | cons l a ih =>
    cases b with
    | nil => simp [level] at he
    | cons l' b =>
      have hl : level a = level b := Nat.succ.inj he
      by_cases h : a = b
      · subst b
        have hne' : l ≠ l' := fun hh => hne (hh ▸ rfl)
        filter_upwards [slope_ne hne' (level a)] with n hn
        rw [support,support,shrink,shrink]
        split
        · split
          · exact Selector.inter _ hn _ _
          · simp
        · simp
      · filter_upwards [ih hl h] with n hn
        exact (card_le_card (inter_subset_inter (support_sub l a n) (support_sub l' b n))).trans hn

end BL.RK
