import Lean_Code.Preduals.Coordinate.Defs

/-!
# Finite grids as finite-coordinate functions with averaging equations

A depth m table has m integer entries and the words of length m at
each of finitely many coordinates. Instead of storing matrices of grid
transitions we use their one-coordinate averaging equations.
-/

open Filter Topology Set
open scoped BigOperators
noncomputable section

namespace BL.A3.Grid

abbrev Bits := ℕ → Bool
abbrev Word (m : ℕ) := Fin m → Bool
abbrev Letter := ℕ ⊕ Bits
abbrev Point := Index → Letter

def initial (m : ℕ) (b : Bits) : Word m := fun j => b j.val
def extend {m : ℕ} (w : Word m) : Bits := fun j => if hj : j < m then w ⟨j,hj⟩ else false

@[simp] theorem initial_extend {m : ℕ} (w : Word m) : initial m (extend w) = w := by
  ext i
  simp [initial, extend]

def Depends (J : Finset Index) (f : Point → ℝ) : Prop :=
  ∀ s t : Point, (∀ i ∈ J, s i = t i) → f s = f t

def Reads (m : ℕ) (f : Point → ℝ) : Prop :=
  ∀ (s : Point) i b c, initial m b = initial m c →
    f (Function.update s i (.inr b)) = f (Function.update s i (.inr c))

def mean (m : ℕ) (f : Point → ℝ) (s : Point) (i : Index) : ℝ :=
  𝔼 w : Word m, f (Function.update s i (.inr (extend w)))

def Stable (m : ℕ) (i : Index) (f : Point → ℝ) : Prop :=
  ∀ (s : Point) (k : ℕ), m ≤ k → f (Function.update s i (.inl k)) = mean m f s i

structure Stage (J : Finset Index) (m : ℕ) (f : Point → ℝ) : Prop where
  dep : Depends J f
  read : Reads m f
  stable : ∀ i, Stable m i f

variable {J L : Finset Index} {m n : ℕ} {f g : Point → ℝ}

theorem reads_mono (h : Reads m f) (hm : m ≤ n) : Reads n f := by
  intro s i b c he
  refine h s i b c ?_
  funext j
  exact congrFun he ⟨j.val, j.isLt.trans_le hm⟩

private theorem mean_succ (h : Reads m f) (s : Point) (i : Index) :
    mean (m+1) f s i = mean m f s i := by
  let e : Bool × Word m ≃ Word (m+1) := Fin.snocEquiv (fun _ => Bool)
  have he (p : Bool × Word m) : initial m (extend (e p)) = p.2 := by
    funext j
    rw [initial, extend, dif_pos (show j.val < m+1 by omega)]
    exact Fin.snoc_castSucc (α := fun _ => Bool) p.1 p.2 j
  have ha := Fintype.expect_equiv e
    (fun p => f (Function.update s i (.inr (extend p.2))))
    (fun w => f (Function.update s i (.inr (extend w))))
    (fun p => h s i _ _ (by rw [initial_extend, he]))
  have hp : (Finset.univ : Finset (Bool × Word m)) = Finset.univ ×ˢ Finset.univ := by ext; simp
  unfold mean
  rw [← ha, hp, Finset.expect_product]
  exact Finset.expect_const Finset.univ_nonempty _

theorem Stage.mono (h : Stage J m f) (hJ : J ⊆ L) (hm : m ≤ n) : Stage L n f := by
  refine ⟨fun s t he => h.dep s t (fun i hi => he i (hJ hi)), reads_mono h.read hm, ?_⟩
  intro i
  induction n, hm using Nat.le_induction with
  | base => exact h.stable i
  | succ k hk ih =>
    intro s r hr
    rw [mean_succ (reads_mono h.read hk), ih s r (by omega)]

theorem Stage.add (h : Stage J m f) (h' : Stage J m g) : Stage J m (f + g) where
  dep s t he := congrArg₂ (· + ·) (h.dep s t he) (h'.dep s t he)
  read s i b c he := congrArg₂ (· + ·) (h.read s i b c he) (h'.read s i b c he)
  stable i s k hk := by
    simp only [Pi.add_apply, h.stable i s k hk, h'.stable i s k hk, mean,
      Finset.expect_add_distrib]

theorem Stage.smul (h : Stage J m f) (a : ℝ) : Stage J m (a • f) where
  dep s t he := congrArg (a * ·) (h.dep s t he)
  read s i b c he := congrArg (a * ·) (h.read s i b c he)
  stable i s k hk := by
    simp only [Pi.smul_apply, smul_eq_mul, h.stable i s k hk, mean, Finset.mul_expect]

theorem stage_const (J : Finset Index) (m : ℕ) (a : ℝ) : Stage J m (fun _ => a) where
  dep _ _ _ := rfl
  read _ _ _ _ _ := rfl
  stable _ _ _ _ := by rw [mean, Finset.expect_const Finset.univ_nonempty]

theorem stable_outside (h : Depends J f) {i : Index} (hi : i ∉ J) : Stable m i f := by
  intro s k _
  have he (l : Letter) : f (Function.update s i l) = f s :=
    h _ _ (fun j hj => Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj) _ _)
  simp only [mean, he, Finset.expect_const Finset.univ_nonempty]

def late (m : ℕ) (a : Letter) : Prop :=
  match a with
  | .inl k => m ≤ k
  | .inr _ => False

open Classical in
def fixAt (m : ℕ) (i : Index) (f : Point → ℝ) (s : Point) :=
  if late m (s i) then mean m f s i else f s

theorem fixed_iff (i : Index) : fixAt m i f = f ↔ Stable m i f := by
  constructor
  · intro h s k hk
    have := congrFun h (Function.update s i (.inl k))
    simpa [fixAt, late, hk, mean, Function.update_idem] using this.symm
  · intro h
    funext s
    unfold fixAt
    split_ifs with hs
    · have hlate : ∃ k, s i = .inl k ∧ m ≤ k := by
        cases hh : s i with
        | inl k => exact ⟨k, rfl, by simpa [hh, late] using hs⟩
        | inr b => simp [hh, late] at hs
      obtain ⟨k,hk,hkm⟩ := hlate
      rw [← h s k hkm, ← hk, Function.update_eq_self]
    · rfl

theorem stable_fixAt (m : ℕ) (i : Index) (f : Point → ℝ) : Stable m i (fixAt m i f) := by
  intro s k hk
  simp [fixAt, mean, late, hk, Function.update_idem]

theorem fixAt_mono (m : ℕ) (i : Index) : Monotone (fixAt m i) := by
  intro f g h s
  unfold fixAt
  split_ifs
  · exact Finset.expect_le_expect (fun _ _ => h _)
  · exact h s

theorem fixAt_sub (m : ℕ) (i : Index) (f g : Point → ℝ) :
    fixAt m i (f - g) = fixAt m i f - fixAt m i g := by
  funext s
  simp only [fixAt, mean, Pi.sub_apply, Finset.expect_sub_distrib]
  split <;> rfl

theorem fixAt_comm (m : ℕ) {i j : Index} (h : i ≠ j) (f : Point → ℝ) :
    fixAt m i (fixAt m j f) = fixAt m j (fixAt m i f) := by
  funext s
  have hi (w : Word m) : Function.update s i (Sum.inr (extend w)) j = s j :=
    Function.update_of_ne (Ne.symm h) _ _
  have hj (w : Word m) : Function.update s j (Sum.inr (extend w)) i = s i :=
    Function.update_of_ne h _ _
  by_cases ha : late m (s i) <;> by_cases hb : late m (s j) <;>
    simp only [fixAt, mean, hi, hj, ha, hb, if_true, if_false]
  rw [Finset.expect_comm]
  simp_rw [Function.update_comm h]

theorem fixAt_dep (h : Depends J f) (hi : i ∈ J) : Depends J (fixAt m i f) := by
  intro s t he
  unfold fixAt
  rw [he i hi, h s t he]
  split_ifs
  · refine Finset.expect_congr rfl (fun w _ => h _ _ ?_)
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    · simp [Function.update_of_ne hji, he j hj]
  · rfl

theorem fixAt_reads (h : Reads m f) (i : Index) : Reads m (fixAt m i f) := by
  intro s j b c hbc
  by_cases hji : j = i
  · subst j
    simpa [fixAt, late] using h s i _ _ hbc
  · unfold fixAt
    rw [Function.update_of_ne (Ne.symm hji), Function.update_of_ne (Ne.symm hji)]
    split
    · refine Finset.expect_congr rfl (fun w _ => ?_)
      rw [Function.update_comm hji, Function.update_comm hji]
      exact h _ _ _ _ hbc
    · exact h _ _ _ _ hbc

end BL.A3.Grid
