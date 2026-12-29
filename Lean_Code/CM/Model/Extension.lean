import Lean_Code.CM.Model.Trace

/-! A bounded trace extension by one threshold bit per free point. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM

namespace Extend

def threshold (q : Free) (f : ℕ → ℝ) (n : ℕ) : Set ℕ :=
  {i | 1 / ((n : ℝ) + 1) < |f i - q.tr f|}

def check (q : Free) (f : ℕ → ℝ) (r : Free) (n : ℕ) : Prop :=
  1 / ((n : ℝ) + 1) < |r.tr f - q.tr f|

theorem outside (q : Free) {f} (hb : Bounded f) (n : ℕ) : threshold q f n ∉ q.val := by
  apply Ultrafilter.compl_mem_iff_notMem.mp
  have ht := ((q.tends hb).sub_const (q.tr f)).abs
  simp only [sub_self, abs_zero] at ht
  exact (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 / ((n : ℝ)+1) by positivity))).mono
    fun _ hi => not_lt_of_ge hi.le

theorem inside {q r : Free} {f} (hb : Bounded f) {n : ℕ} (h : check q f r n) :
    threshold q f n ∈ r.val :=
  ((r.tends hb).sub_const (q.tr f)).abs.eventually (lt_mem_nhds h)

def extend (q : Free) (f : ℕ → ℝ) (u : Pt) :=
  if h : ∃ n, check q f u.1 n then
    if threshold q f (Nat.find h) ∈ u.2 then u.1.tr f else q.tr f
  else q.tr f

theorem bound (q : Free) {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C)
    (u : Pt) : |extend q f u| ≤ C := by
  unfold extend
  split_ifs <;> exact Free.tr_bound _ hC hf

private theorem fixed {q r : Free} {f} (hb : Bounded f) {L : Filter Pt}
    (ha : Approaches q r L) (hr : ∀ᶠ u in L, u.1 = r) :
    Tendsto (extend q f) L (𝓝 (r.tr f)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : ∃ n, check q f r n
  · have hs := ha.2 _ (outside q hb (Nat.find h))
    filter_upwards [hr,hs] with u hu hs
    have hu' := hs.mpr (inside hb (Nat.find_spec h))
    unfold extend
    rw [hu, dif_pos h, if_pos hu']
  · have he : r.tr f = q.tr f := by
      by_contra hn
      exact h (exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hn)))
    filter_upwards [hr] with u hu
    unfold extend
    rw [hu,dif_neg h,he]

private theorem at_zero {q : Free} {f} (hb : Bounded f) {L : Filter Pt}
    (ha : Approaches q q L) : Tendsto (extend q f) L (𝓝 (q.tr f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  have hm : ∀ᶠ u in L, ∀ n ∈ Finset.range (N+1), threshold q f n ∉ u.2 := by
    refine (eventually_all_finset (Finset.range (N+1))).mpr fun n _ => ?_
    have h := outside q hb n
    exact (ha.2 _ h).mono fun _ he hu => h (he.mp hu)
  filter_upwards [hm] with u hu
  rw [Real.dist_eq]
  unfold extend
  split
  next h =>
    split
    next ht =>
      by_contra! hge
      have hle : Nat.find h ≤ N := Nat.find_min' h (lt_of_lt_of_le hN hge)
      exact hu _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) ht
    · simpa only [sub_self,abs_zero] using hε
  · simpa only [sub_self,abs_zero] using hε

theorem trace (q : Free) {f} (hb : Bounded f) : Trace q f (extend q f) := by
  intro r L ha
  refine ⟨_,r.tends hb,?_⟩
  rcases ha.1 with h|h
  · subst r
    exact at_zero hb ha
  · exact fixed hb ha h

end Extend

def flag (A : Set ℕ) (i : ℕ) : ℝ := if i ∈ A then 1 else 0

theorem flag_le (A : Set ℕ) (i : ℕ) : |flag A i| ≤ 1 := by
  unfold flag
  split <;> simp

theorem flag_tends (A : Set ℕ) (r : Free) :
    Tendsto (flag A) r.filt (𝓝 (if A ∈ r.val then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : A ∈ r.val
  · filter_upwards [show ∀ᶠ n in r.filt, n ∈ A from h] with n hn
    simp [flag,h,hn]
  · filter_upwards [show ∀ᶠ n in r.filt, n ∉ A from Ultrafilter.compl_mem_iff_notMem.mpr h]
      with n hn
    simp [flag,h,hn]

theorem flag_trace (q : Free) (A : Set ℕ) (hA : A ∉ q.val) :
    Trace q (flag A) (fun u => if A ∈ u.2 then 1 else 0) := by
  intro r L h
  refine ⟨_,flag_tends A r,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h.2 _ hA] with u hu
  simp [hu]

def loc (A : Set ℕ) (f : ℕ → ℝ) (u : Pt) : ℝ :=
  if A ∈ u.2 then u.1.tr f else 0

theorem loc_trace (q : Free) {A : Set ℕ} (hA : A ∉ q.val) {f} (hb : Bounded f) :
    Trace q (fun n => flag A n * f n) (loc A f) := by
  intro r L h
  refine ⟨_, (flag_tends A r).mul (r.tends hb), tendsto_const_nhds.congr' ?_⟩
  rcases h.1 with he|hr
  · subst r
    filter_upwards [h.2 _ hA] with u hu
    simp [loc,hu,hA]
  · filter_upwards [h.2 _ hA,hr] with u hu he
    simp [loc,hu,he]

end BL.CM
