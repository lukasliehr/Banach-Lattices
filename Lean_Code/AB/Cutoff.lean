import Lean_Code.AB.Global

/-!
# Continuous realizations of one downward step

A cutoff vanishes on the closed set of forbidden points. At each
individual code it eventually attains the exact indicator value.
-/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace BL.AB

def forbidden (n : Level) (t : Path) : Set X :=
  (I n.val)ᶜ ∪ closure (point n '' {v | mark t v = 0})

lemma forbidden_closed (n : Level) (t : Path) : IsClosed (forbidden n t) :=
  (I_open n.val).isClosed_compl.union isClosed_closure

lemma forbidden_ne (n : Level) (t : Path) : (forbidden n t).Nonempty :=
  ⟨0, Or.inl (show (0:X) ∉ I n.val from fun hx => (d_pos n.val).not_ge hx.1.le)⟩

lemma forbidden_anti (n : Level) (t : Path) {i j : ℕ} (h : i ≤ j) :
    forbidden n (j :: t) ⊆ forbidden n (i :: t) := by
  apply union_subset_union (Subset.refl _)
  apply closure_mono
  apply image_mono
  intro v hv
  exact le_antisymm ((mark_mono t v h).trans_eq hv) (mark_nn _ _)

lemma allowed (n : Level) (t : Path) (v : Code) (h : mark t v = 1) :
    point n v ∉ forbidden n t := by
  rintro (hc|hc)
  · exact hc (point_mem n v)
  obtain ⟨U, hU, hv, _, ht⟩ := mark_open n v {t}
  obtain ⟨_, hx, w, hw, rfl⟩ := mem_closure_iff.mp hc U hU hv
  have he := ht w hx t (Finset.mem_singleton_self _)
  exact zero_ne_one ((show mark t w = 0 from hw).symm.trans (he.trans h))

def cutoff (n : Level) (t : Path) (m : ℕ) (x : X) :=
  min 1 ((m : ℝ) * Metric.infDist x (forbidden n (m :: t)))

lemma cutoff_cont (n : Level) (t : Path) (m : ℕ) : Continuous (cutoff n t m) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))

lemma cutoff_nn (n : Level) (t : Path) (m : ℕ) (x : X) : 0 ≤ cutoff n t m x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)

lemma cutoff_mono (n : Level) (t : Path) (x : X) : Monotone fun m => cutoff n t m x := by
  intro i j h
  exact min_le_min le_rfl (mul_le_mul (Nat.cast_le.mpr h)
    (Metric.infDist_le_infDist_of_subset (forbidden_anti n t h) (forbidden_ne _ _))
      Metric.infDist_nonneg (Nat.cast_nonneg _))

lemma cutoff_zero (n : Level) (t : Path) (m : ℕ) {x : X}
    (hx : x ∈ forbidden n (m :: t)) : cutoff n t m x = 0 := by
  simp [cutoff, Metric.infDist_zero_of_mem hx]

lemma cutoff_le (n : Level) (t : Path) (m : ℕ) (v : Code) :
    cutoff n t m (point n v) ≤ mark (m :: t) v := by
  rcases mark_cases (m :: t) v with h|h
  · rw [h]
    exact (cutoff_zero n t m (Or.inr (subset_closure (mem_image_of_mem _ h)))).le
  · rw [h]
    exact min_le_left _ _

lemma cutoff_eventually (n : Level) (t : Path) (v : Code) :
    ∀ᶠ m in atTop, cutoff n t m (point n v) = mark t v := by
  rcases mark_cases t v with h|h
  · exact Eventually.of_forall fun m =>
      le_antisymm ((cutoff_le n t m v).trans (mark_child t m v))
        (h.le.trans (cutoff_nn _ _ _ _))
  let k := v (key t)
  have hk : mark (k :: t) v = 1 := by rw [mark_cons, if_pos (le_refl _), h]
  have hpos := ((forbidden_closed n (k :: t)).notMem_iff_infDist_pos
    (forbidden_ne _ _)).mp (allowed n _ v hk)
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / Metric.infDist (point n v) (forbidden n (k :: t)))
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop R] with m hkm hRm
  rw [h]
  apply min_eq_left
  have h1 := (div_lt_iff₀ hpos).mp (hR.trans_le (Nat.cast_le.mpr hRm))
  exact h1.le.trans (mul_le_mul_of_nonneg_left
    (Metric.infDist_le_infDist_of_subset (forbidden_anti n t hkm) (forbidden_ne _ _))
    (Nat.cast_nonneg _))

private lemma dot_cont (n : Level) (l : Entries) (m : ℕ) :
    Continuous (fun x => dot l (fun t => cutoff n t m x)) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    simp only [dot_cons]
    exact (continuous_const.mul (cutoff_cont _ _ _)).add ih

def localSum (n : Level) (l : Entries) (m : ℕ) : E :=
  ⟨fun x => dot l (fun t => cutoff n t m x), dot_cont n l m⟩

lemma localSum_nn (n : Level) (l : Entries) (m : ℕ) : 0 ≤ localSum n l m :=
  ContinuousMap.le_def.mpr fun x => dot_nonneg l fun t => cutoff_nn n t m x

lemma localSum_mono (n : Level) (l : Entries) : Monotone (localSum n l) :=
  fun _ _ h => ContinuousMap.le_def.mpr fun x => dot_mono l fun t => cutoff_mono n t x h

lemma localSum_off (n : Level) (l : Entries) (m : ℕ) {x : X} (hx : x ∉ I n.val) :
    localSum n l m x = 0 := by
  have h (t) : cutoff n t m x = 0 := cutoff_zero n t m (Or.inl hx)
  simp [localSum, dot, h]

lemma localSum_eventually (n : Level) (l : Entries) (v : Code) :
    ∀ᶠ m in atTop, localSum n l m (point n v) = eval l v := by
  simp only [localSum, ContinuousMap.coe_mk, eval]
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    filter_upwards [cutoff_eventually n t v, ih] with m hm hl
    rw [dot_cons, dot_cons, hm, hl]

lemma localSum_le (n : Level) (l : Entries) (v : Code) (m : ℕ) :
    localSum n l m (point n v) ≤ eval (l.map (fun p => (m :: p.1, p.2))) v := by
  rw [eval, dot_push]
  exact dot_mono l fun t => cutoff_le n t m v

lemma cost_push (L : ℝ) (n : Level) (l : Entries) (m j : ℕ) :
    cost L n j (l.map (fun p => (m :: p.1, p.2))) = cost L n (j+1) l := by
  rw [cost, dot_push, cost]
  simp only [weight_child]

end BL.AB
