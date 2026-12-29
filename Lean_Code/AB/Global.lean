import Lean_Code.AB.Covers

/-! # The stage norms and the candidate Fatou minorant -/

open Filter Topology Set

noncomputable section

namespace BL.AB

def supGauge (r : Level → Gauge) (f : E) := sSup (Set.range fun n => r n f)
def globalNorm (L : ℝ) (j : ℕ) := supGauge (fun n => piece L n j)
def minorant (L : ℝ) := supGauge (fun n f => D L n.val * localMax n f)

lemma supGauge_le {r : Level → Gauge} {f : E} {C : ℝ}
    (h : ∀ n, r n f ≤ C) : supGauge r f ≤ C := by
  apply csSup_le
  · exact ⟨_, mem_range_self (⟨1, le_rfl⟩ : Level)⟩
  · rintro _ ⟨n, rfl⟩
    exact h n

lemma le_supGauge {r : Level → Gauge} (hb : ∀ n f, r n f ≤ ‖f‖)
    (n : Level) (f : E) : r n f ≤ supGauge r f :=
  le_csSup (show BddAbove (range fun i => r i f) from
    ⟨‖f‖, by rintro _ ⟨i,rfl⟩; exact hb i f⟩) (mem_range_self n)

lemma supGauge_valid {r : Level → Gauge} (hr : ∀ n, SolidGauge (r n))
    (hb : ∀ n f, r n f ≤ ‖f‖) : SolidGauge (supGauge r) := by
  refine ⟨fun f => ((hr ⟨1,le_rfl⟩).nn _).trans (le_supGauge hb _ f), ?_, ?_, ?_⟩
  · intro f g
    apply supGauge_le
    exact fun n => ((hr n).add _ _).trans (add_le_add (le_supGauge hb n _) (le_supGauge hb n _))
  · intro c f
    apply supGauge_le
    exact fun n => ((hr n).scale _ _).trans
      (mul_le_mul_of_nonneg_left (le_supGauge hb n _) (abs_nonneg _))
  · intro f g h
    apply supGauge_le
    exact fun n => ((hr n).solid _ _ h).trans (le_supGauge hb n _)

lemma localMax_valid (n : Level) : SolidGauge (localMax n) := by
  refine ⟨localMax_nonneg n, ?_, ?_, ?_⟩
  · intro f g
    apply localMax_le
    intro v
    exact (abs_add_le (f (point n v)) (g (point n v))).trans
      (add_le_add (point_le_max n f v) (point_le_max n g v))
  · intro c f
    apply localMax_le
    intro v
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (point_le_max _ _ _) (abs_nonneg _)
  · intro f g h
    apply localMax_le
    intro v
    exact (show |f (point n v)| ≤ |g (point n v)| from ContinuousMap.le_def.mp h _).trans
      (point_le_max n g v)

lemma SolidGauge.mul {r : Gauge} (hr : SolidGauge r) {c : ℝ} (hc : 0 ≤ c) :
    SolidGauge fun f => c * r f := by
  refine ⟨fun f => mul_nonneg hc (hr.nn _), fun f g => ?_, fun a f => ?_,
    fun f g h => mul_le_mul_of_nonneg_left (hr.solid _ _ h) hc⟩
  · simpa only [mul_add] using mul_le_mul_of_nonneg_left (hr.add f g) hc
  · exact (mul_le_mul_of_nonneg_left (hr.scale _ _) hc).trans_eq (mul_left_comm _ _ _)

variable {L : ℝ} (hL : 1 < L)

include hL

lemma le_global (n : Level) (j : ℕ) (f : E) : piece L n j f ≤ globalNorm L j f :=
  le_supGauge (r := fun n => piece L n j) (fun n f => piece_norm hL n j f) n f

lemma weighted_bound (n : Level) (f : E) : D L n.val * localMax n f ≤ ‖f‖ :=
  (mul_le_of_le_one_left (localMax_nonneg _ _) (D_le hL _)).trans (localMax_norm n f)

lemma le_minorant (n : Level) (f : E) : D L n.val * localMax n f ≤ minorant L f :=
  le_supGauge (r := fun n f => D L n.val * localMax n f) (weighted_bound hL) n f

lemma minorant_le (j : ℕ) (f : E) : minorant L f ≤ globalNorm L j f :=
  supGauge_le fun n => (piece_floor hL n j f).trans (le_global hL n j f)

lemma minorant_norm : LatticeNorm (minorant L) := by
  refine (supGauge_valid (r := fun n f => D L n.val * localMax n f)
    (fun n => (localMax_valid n).mul (D_pos hL _).le) (weighted_bound hL)).toNorm ?_
  intro f hf
  change minorant L f = 0 at hf
  have ht : |f| ≤ 0 := by
    apply point_le
    intro n v
    have hh := le_minorant hL n f
    rw [hf] at hh
    exact (point_le_max n f v).trans (nonpos_of_mul_nonpos_right hh (D_pos hL _))
  exact le_antisymm ((le_abs_self f).trans ht) (neg_nonpos.mp ((neg_le_abs f).trans ht))

lemma stage_norm (j : ℕ) : LatticeNorm (globalNorm L j) := by
  apply (supGauge_valid (r := fun n => piece L n j)
    (fun n => piece_valid hL n j) (fun n => piece_norm hL n j)).toNorm
  intro f hf
  exact (minorant_norm hL).eq_zero
    (le_antisymm ((minorant_le hL j f).trans_eq hf) ((minorant_norm hL).nonneg f))

lemma stage_dec (j : ℕ) (f : E) : globalNorm L (j+1) f ≤ globalNorm L j f :=
  supGauge_le fun n => (piece_dec hL n j f).trans (le_global hL n j f)

lemma stage_factor (j : ℕ) (f : E) : globalNorm L j f ≤ L * globalNorm L (j+1) f :=
  supGauge_le fun n => (piece_factor hL n j f).trans
    (mul_le_mul_of_nonneg_left (le_global hL n (j+1) f) (zero_lt_one.trans hL).le)

lemma stage_bound (j : ℕ) (f : E) :
    globalNorm L j f ≤ max (minorant L f) (D L j * ‖f‖) := by
  apply supGauge_le
  intro n
  apply le_trans (piece_root hL n j f)
  rcases le_total n.val j with h|h
  · rw [min_eq_left h]
    exact le_max_of_le_left (le_minorant hL _ _)
  · rw [min_eq_right h]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (localMax_norm n f) (D_pos hL j).le)

theorem stage_tendsto (f : E) : Tendsto (fun j => globalNorm L j f) atTop (𝓝 (minorant L f)) := by
  have ht : Tendsto (fun j => max (minorant L f) (D L j * ‖f‖)) atTop (𝓝 (minorant L f)) := by
    simpa only [zero_mul, max_eq_left ((minorant_norm hL).nonneg f)] using
      (tendsto_const_nhds (x := minorant L f)).max ((D_tendsto hL).mul_const ‖f‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => minorant_le hL j f) (fun j => stage_bound hL j f)

theorem minorant_fatou : Weak True (minorant L) 1 := by
  refine ⟨le_rfl, fun A f hA _ hp hl M hb => ?_⟩
  obtain ⟨a, ha⟩ := hA
  have hf := (hp trivial a ha).trans (hl.1 ha)
  rw [one_mul]
  apply supGauge_le
  intro n
  rw [mul_comm, ← le_div_iff₀ (D_pos hL _)]
  apply localMax_le
  intro v
  rw [abs_of_nonneg (show 0 ≤ f (point n v) from ContinuousMap.le_def.mp hf _)]
  apply localBound hl (I_open n.val) (point_local_dense n) _ (point_mem n v)
  rintro g hg x ⟨_, w, rfl⟩
  have h := (le_minorant hL n g).trans (hb g hg)
  rw [mul_comm, ← le_div_iff₀ (D_pos hL _)] at h
  exact (le_abs_self _).trans ((point_le_max n g w).trans h)

end BL.AB
