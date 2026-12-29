import Lean_Code.AB.Cutoff

/-! # Continuous increasing approximants with the preceding stage cost -/

open Filter Topology Set

noncomputable section

namespace BL.AB

private def level (i : ℕ) : Level := ⟨i+1, Nat.succ_pos i⟩

private lemma level_surj : Function.Surjective level := by
  intro n
  exact ⟨n.val - 1, Subtype.ext (Nat.sub_add_cancel n.property)⟩

private def total (l : Level → Entries) (m : ℕ) : E :=
  ∑ i ∈ Finset.range m, localSum (level i) (l (level i)) m

private lemma total_mono (l : Level → Entries) : Monotone (total l) := by
  intro a b hab
  unfold total
  apply le_trans (Finset.sum_le_sum (s := Finset.range a)
    (fun i _ => localSum_mono (level i) (l (level i)) hab))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun _ _ _ => localSum_nn _ _ _)

/-- At a test point exactly one interval can contribute. -/
private lemma total_point (l : Level → Entries) (i m : ℕ) (v : Code) :
    total l m (point (level i) v) =
      if i ∈ Finset.range m then localSum (level i) (l (level i)) m (point (level i) v) else 0 := by
  unfold total
  rw [ContinuousMap.sum_apply]
  have h (k : ℕ) (hne : k ≠ i) :
      localSum (level k) (l (level k)) m (point (level i) v) = 0 := by
    apply localSum_off
    intro hx
    have hh := congrArg Subtype.val (I_unique (m := level k) hx (point_mem (level i) v))
    exact hne (Nat.succ.inj hh)
  split_ifs with hi
  · exact Finset.sum_eq_single_of_mem i hi fun k _ => h k
  · exact Finset.sum_eq_zero fun k hk => h k (fun he => hi (he ▸ hk))

def approximants (f : E) (l : Level → Entries) (m : ℕ) := |f| ⊓ total l m

lemma approx_nn (f : E) (l : Level → Entries) (m : ℕ) : 0 ≤ approximants f l m :=
  le_inf (abs_nonneg _) (Finset.sum_nonneg fun _ _ => localSum_nn _ _ _)

lemma approx_mono (f : E) (l : Level → Entries) : Monotone (approximants f l) :=
  fun _ _ h => inf_le_inf le_rfl (total_mono l h)

lemma approx_lub (f : E) (l : Level → Entries) (hl : ∀ n, cover n (l n) f) :
    IsLUB (range (approximants f l)) |f| := by
  constructor
  · rintro _ ⟨m,rfl⟩
    exact inf_le_left
  intro b hb
  apply point_le
  intro n v
  obtain ⟨i, rfl⟩ := level_surj n
  obtain ⟨m, hm, hv⟩ := ((eventually_gt_atTop i).and (localSum_eventually (level i)
    (l (level i)) v)).exists
  have he := ContinuousMap.le_def.mp (hb (mem_range_self m)) (point (level i) v)
  rw [approximants, ContinuousMap.inf_apply, total_point, if_pos (Finset.mem_range.mpr hm),
    hv, ContinuousMap.abs_apply, inf_eq_left.mpr (hl (level i) v)] at he
  exact he

lemma approx_cover (f : E) (l : Level → Entries) (m : ℕ) (n : Level) :
    cover n ((l n).map (fun p => (m :: p.1, p.2))) (approximants f l m) := by
  intro v
  rw [abs_of_nonneg (show 0 ≤ approximants f l m _ from
    ContinuousMap.le_def.mp (approx_nn _ _ _) _)]
  refine le_trans ?_ (localSum_le n (l n) v m)
  rw [approximants, ContinuousMap.inf_apply]
  apply inf_le_of_right_le
  obtain ⟨i, rfl⟩ := level_surj n
  rw [total_point]
  split
  · exact le_rfl
  · exact ContinuousMap.le_def.mp (localSum_nn _ _ _) _

theorem upper {L : ℝ} (hL : 1 < L) (j : ℕ) (f : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ → E, Monotone u ∧ (∀ i, 0 ≤ u i) ∧ IsLUB (range u) |f| ∧
      ∀ i, globalNorm L j (u i) ≤ globalNorm L (j+1) f + ε := by
  choose l hl hc using fun n => choose_cover (L := L) n (j+1) f hε
  refine ⟨approximants f l, approx_mono _ _, approx_nn _ _, approx_lub f l hl, ?_⟩
  intro m
  apply supGauge_le
  intro n
  apply le_trans (piece_le hL j (approx_cover f l m n))
  rw [cost_push]
  exact (hc n).le.trans (add_le_add_left (le_global hL n _ _) _)

end BL.AB
