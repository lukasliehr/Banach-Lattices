import Lean_Code.CM.Base.Insert

/-! Witnesses with identical values of the exact sum-cost functional. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

def singleRow (l : ℕ) (b : ℕ → ℝ) (n k : ℕ) := if k = l then b n else 0

theorem singleRow_le {l k n : ℕ} {b : ℕ → ℝ} {M : ℝ} (hb : |b n| ≤ M) :
    |singleRow l b n k| ≤ M := by
  unfold singleRow
  split
  · exact hb
  · rw [abs_zero]; exact (abs_nonneg _).trans hb

theorem singleRow_null (l : ℕ) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (g : Sel) :
    Tendsto (fun n => singleRow l b n (g n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  exact (singleRow_le (le_refl |b n|)).trans_lt hn

def valSeq (n : ℕ) := (root n)⁻¹

theorem valSeq_pos (n : ℕ) : 0 < valSeq n := inv_pos.mpr (root_pos n)
theorem valSeq_le (n : ℕ) : |valSeq n| ≤ 1 := by
  rw [abs_of_pos (valSeq_pos _),valSeq,inv_le_one₀ (root_pos _)]
  exact root_one _
theorem valSeq_null : Tendsto valSeq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp root_grow

def witness (l : ℕ) : Y :=
  El.make space (pair (singleRow l valSeq) 0) (ok_scalar (singleRow_null l valSeq_null))
    ⟨1,zero_le_one,by
      rintro (⟨n,k⟩|⟨h,q,u⟩)
      · exact singleRow_le (valSeq_le n)
      · simp [pair]⟩

@[simp] theorem witness_sc (l n k) : sc (witness l) n k = if k = l then valSeq n else 0 := rfl
@[simp] theorem witness_ax (l h q t) : ax (witness l) h q t = 0 := rfl

theorem witness_embed (m) : embed m (Row.J m valSeq valSeq_null) = witness (m+1) :=
  ext (fun _ _ => rfl) (fun _ _ _ => embed_scalar _ _ _ _ _)

def transfer (l r : ℕ) (u : X) : X :=
  El.make _ (fun i => singleRow l (fun n => El.val u (n,r)) i.1 i.2) trivial
    ⟨‖u‖,norm_nonneg _,fun i => singleRow_le (El.le u (i.1,r))⟩

theorem transfer_le (l r : ℕ) (u : X) : ‖transfer l r u‖ ≤ ‖u‖ :=
  El.bound _ (norm_nonneg _) (fun i => singleRow_le (l:=l) (k:=i.2) (n:=i.1)
    (b := fun j => El.val u (j,r)) (El.le u (i.1,r)))

theorem residual_le (l r : ℕ) (u : X) :
    ‖witness l - inc (transfer l r u)‖ ≤ ‖witness r - inc u‖ := by
  apply bounds _ (norm_nonneg _)
  · intro n k
    rw [sc_sub,witness_sc,inc_sc]
    change |(if k = l then valSeq n else 0) -
      singleRow l (fun i => El.val u (i,r)) n k / weight n| ≤ _
    by_cases h : k = l
    · simpa only [singleRow,if_pos h,sc_sub,witness_sc,if_true,inc_sc] using
        (sc_le (witness r - inc u) n r)
    · simp [singleRow,h]
  · simp

theorem witness_le (l r : ℕ) {t : ℝ} (ht : 0 < t) :
    K inc t (witness l) ≤ K inc t (witness r) := by
  apply le_k inc ht
  intro u
  exact (k_le inc ht _ (transfer l r u)).trans
    (add_le_add (transfer_le l r u) (mul_le_mul_of_nonneg_left (residual_le l r u) ht.le))

theorem witness_eq (l r : ℕ) (t : ℝ) (ht : 0 < t) :
    K inc t (witness l) = K inc t (witness r) :=
  le_antisymm (witness_le _ _ ht) (witness_le _ _ ht)

theorem unit_scalar (m i) : Scalar (embed m (Row.basis m i)) :=
  embed_scalar m (Row.null_single i)

theorem unit_range (m i) : embed m (Row.basis m i) ∈ range inc := by
  apply in_range (unit_scalar m i) (weight_pos i).le
  intro n l
  simp only [embed_sc,Row.fst_basis]
  by_cases hn : n = i
  · subst n
    by_cases hl : l = m+1 <;> simp [hl,(weight_pos i).le]
  · simp [hn,(weight_pos i).le]

def before (m n : ℕ) : X :=
  El.make _ (fun i => if i.2 = m+1 ∧ i.1 ≤ n then root i.1 else 0) trivial
    ⟨root n,(root_pos _).le,by
      intro i
      dsimp only
      split
      next h => rw [abs_of_pos (root_pos _)]; exact root_mono h.2
      · simpa using (root_pos n).le⟩

theorem before_bound (m n : ℕ) : ‖before m n‖ ≤ root n := by
  apply El.bound _ (root_pos _).le
  intro i
  change |if i.2 = m+1 ∧ i.1 ≤ n then root i.1 else 0| ≤ root n
  split
  next h => rw [abs_of_pos (root_pos _)]; exact root_mono h.2
  · simpa using (root_pos n).le

theorem before_sc (m n i l) :
    sc (inc (before m n)) i l = if l = m+1 ∧ i ≤ n then valSeq i else 0 := by
  rw [inc_sc]
  change (if l = m+1 ∧ i ≤ n then root i else 0) / weight i = _
  split
  · rw [weight,valSeq]
    have h := root_pos i
    field_simp
  · simp

def pastRemoved (m n : ℕ) : Y :=
  witness (m+1) - inc (before m n) - valSeq (n+1) • embed m (Row.basis m (n+1))

theorem future_bound (m n : ℕ) : ‖pastRemoved m n‖ ≤ valSeq (n+1+1) := by
  apply bounds _ (valSeq_pos _).le
  · intro i l
    have hm : sc (valSeq (n+1) • embed m (Row.basis m (n+1))) i l =
        valSeq (n+1) * sc (embed m (Row.basis m (n+1))) i l := rfl
    simp only [pastRemoved,sc_sub,hm,witness_sc,before_sc,embed_sc,Row.fst_basis]
    by_cases hl : l = m + 1
    · rcases lt_trichotomy i (n+1) with hi|hi|hi
      · simp [hl,show i ≤ n by omega,hi.ne,(valSeq_pos _).le]
      · simp [hl,hi,(valSeq_pos _).le]
      · simp only [hl, if_true,show ¬i ≤ n by omega,and_false,if_false, hi.ne',mul_zero,sub_zero]
        rw [abs_of_pos (valSeq_pos i)]
        exact (inv_anti₀ (root_pos _) (root_mono hi))
    · simp [hl,(valSeq_pos _).le]
  · intro g q t
    have hz : ax (valSeq (n+1) • embed m (Row.basis m (n+1))) g q t =
        valSeq (n+1) * ax (embed m (Row.basis m (n+1))) g q t := rfl
    simp [pastRemoved,hz,unit_scalar m (n+1) g q t,(valSeq_pos _).le]

end BL.CM.Base
