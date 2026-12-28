import Lean_Code.Core.Dual.Null
import Lean_Code.Core.Band.Existence

/-!
# Countably many positive tests on one dual order interval

At each stage project onto the band missed by one almost norming vector.
The removed parts are disjoint. The interval hypothesis forces their norms
to vanish, hence no nonzero vector is missed by the entire sequence.
-/

open Filter Topology
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

theorem dual_almost_norming (f : StrongDual ℝ X) :
    ∃ x : X, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ (0 ≤ f → ‖f‖ ≤ 2 * f x) := by
  by_cases hp : 0 ≤ f
  · by_cases hf : f = 0
    · exact ⟨0, le_rfl, by simp, by simp [hf]⟩
    by_contra! hn
    have hu : ‖f‖ ≤ ‖f‖ / 2 := by
      apply f.opNorm_le_bound (by positivity)
      intro y
      by_cases hy : y = 0
      · simp [hy]
      have hpos := norm_pos_iff.mpr hy
      let x := ‖y‖⁻¹ • |y|
      have hx : 0 ≤ x := smul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg y)
      have hb : ‖x‖ ≤ 1 := by
        unfold x
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          norm_abs_eq_norm, inv_mul_cancel₀ hpos.ne']
      have h := (hn x hx hb).2
      unfold x at h
      rw [map_smul, smul_eq_mul] at h
      have hh : ‖y‖⁻¹ * f |y| < ‖f‖ / 2 := by linarith
      rw [inv_mul_lt_iff₀ hpos, mul_comm] at hh
      rw [Real.norm_eq_abs]
      exact (F8.Rep.mono_abs (dual_mono_iff.mpr hp) y).trans hh.le
    linarith [norm_pos_iff.mpr hf]
  · exact ⟨0, le_rfl, by simp, fun h => (hp h).elim⟩

/-- Countable detection of all nonzero positive vectors below a fixed
positive continuous linear functional. -/
theorem countable_dual_tests (z : StrongDual ℝ X) (hz : 0 ≤ z)
    (hinterval : ∀ d : ℕ → StrongDual ℝ X,
      (∀ n, 0 ≤ d n) → (∀ n, d n ≤ z) → Pairwise (fun i j => DisjointVec (d i) (d j)) →
      Tendsto (fun n => ‖d n‖) atTop (𝓝 0)) :
    ∃ y : ℕ → X, (∀ n, 0 ≤ y n ∧ ‖y n‖ ≤ 1) ∧
      ∀ u : StrongDual ℝ X, 0 ≤ u → u ≤ z → u ≠ 0 → ∃ n, 0 < u (y n) := by
  choose x hx hb ht using fun f : StrongDual ℝ X => dual_almost_norming f
  let P (f : StrongDual ℝ X) := bandProj dual_complete (dualNull_band (hx f))
  have hp (f : StrongDual ℝ X) : IsBandProjection (P f) :=
    bandProj_is dual_complete (dualNull_band (hx f))
  let q : ℕ → StrongDual ℝ X := Nat.rec z (fun _ f => P f f)
  have hqpos (n : ℕ) : 0 ≤ q n := by
    induction n with
    | zero => exact hz
    | succ n ih => exact (hp _).pos ih
  have ha : Antitone q := antitone_nat_of_succ_le fun n => (hp _).le (hqpos n)
  let d (n : ℕ) := q n - q (n+1)
  have hdpos (n) : 0 ≤ d n := sub_nonneg.mpr (ha (Nat.le_succ n))
  have hdle (n) : d n ≤ q n := sub_le_self _ (hqpos (n+1))
  have hor {i j : ℕ} (h : i < j) : DisjointVec (d i) (d j) := by
    have hh : DisjointVec (d i) (q (i+1)) := ((hp _).disjoint_parts (q i)).symm
    apply hh.mono_right
    rw [abs_of_nonneg (hdpos _), abs_of_nonneg (hqpos (i+1))]
    exact (hdle j).trans (ha h)
  have hpair : Pairwise (fun i j => DisjointVec (d i) (d j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact hor h
    · exact (hor h).symm
  have hdlim := hinterval d hdpos (fun n => (hdle n).trans (ha (Nat.zero_le n))) hpair
  have hbound (n) : ‖q n‖ ≤ 2 * ‖d n‖ := by
    have he : q (n+1) (x (q n)) = 0 := (mem_dualNull_of_pos (hx := hx (q n))
      (hqpos (n+1))).mp (bandProj_mem dual_complete (dualNull_band (hx (q n))) (q n))
    have hu := (Real.le_norm_self _).trans ((d n).le_opNorm_of_le (hb (q n)))
    rw [show d n = q n - q (n+1) from rfl, sub_apply, he, sub_zero, mul_one] at hu
    exact (ht (q n) (hqpos n)).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hlim : Tendsto (fun n => ‖q n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa using hdlim.const_mul 2)
  refine ⟨fun n => x (q n), fun n => ⟨hx _, hb _⟩, ?_⟩
  intro u hu huz hne
  by_contra! h
  have hle (n : ℕ) : u ≤ q n := by
    induction n with
    | zero => exact huz
    | succ n ih =>
      have he := le_antisymm (h n) (dual_nonneg_iff.mp hu _ (hx (q n)))
      have hm : u ∈ dualNull _ (hx (q n)) := (mem_dualNull_of_pos hu).mpr he
      have hfix : P (q n) u = u := bandProj_fixed dual_complete (dualNull_band _) hm
      exact hfix.ge.trans ((hp _).mono ih)
  apply hne
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun n => norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg hu).le.trans ((hle n).trans (le_abs_self _)))

end BL
