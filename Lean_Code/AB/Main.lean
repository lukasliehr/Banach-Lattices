import Lean_Code.AB.Statement
import Lean_Code.AB.Step
import Lean_Code.AB.Completeness

/-! # Fremlin AB with a prescribed optimal weak Fatou constant -/

open Filter Topology Set

noncomputable section

namespace BL.AB

variable {L : ℝ} (hL : 1 < L)

include hL in
theorem incomplete : ¬Complete (globalNorm L 0) := by
  intro hc
  have hp := stage_norm hL 0
  obtain ⟨C, hC, h⟩ := complete hp hc
  have ha := add_pos_of_nonneg_of_pos (hp.nonneg 1) zero_lt_one
  apply noEquivalent hL
  refine ⟨fun f => ‖f‖, _, C, supNorm, supFatou.seq, inv_pos.mpr ha, hC, fun f => ⟨?_, h f⟩⟩
  rw [inv_mul_le_iff₀ ha]
  exact (hp.le_sup f).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- The same stage-zero norm witnesses all conclusions. -/
theorem main : BL.Targets.ab := by
  intro L hL
  have hp := stage_norm hL 0
  have hw := stage_weak hL 0
  have hs := signed hp hw
  have hq := minorant_norm hL
  have hf := minorant_fatou hL
  have hle : minorant L ≤ globalNorm L 0 := minorant_le hL 0
  have hg (r : Gauge) (hr : LatticeNorm r) (hk : Seq r 1) (hrp : r ≤ globalNorm L 0) :
      r ≤ minorant L := fun f => by
    simpa only [one_mul] using greatest hL hr hk zero_lt_one
      (fun g => (hrp g).trans_eq (one_mul _).symm) f
  refine ⟨globalNorm L 0, hp, incomplete hL,
    ⟨hw, fun K h => optimal hL 0 (Weak.seq h)⟩,
    ⟨hs, fun K h => optimal hL 0 (Weak.seq h)⟩,
    ⟨hw.seq, fun K h => optimal hL 0 h⟩,
    ⟨⟨hq,hf,hle⟩, ?_⟩, ⟨⟨hq,hf.seq,hle⟩, ?_⟩, noEquivalent hL, ?_⟩
  · rintro r ⟨hr, hk, hrp⟩
    exact hg r hr (Weak.seq hk) hrp
  · rintro r ⟨hr, hk, hrp⟩
    exact hg r hr hk hrp
  · intro n hn
    let i : Level := ⟨n,hn⟩
    refine ⟨bump i, bump_nonneg i, bump_le i, bump_off i, ?_, bump_minorant hL i⟩
    rw [bump_stage hL, min_eq_right (Nat.zero_le _), D_zero]

end BL.AB
