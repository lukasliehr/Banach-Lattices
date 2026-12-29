import Lean_Code.RK.Request

/-! # The row test attached to a chosen request -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

namespace Batch
variable {C : Type} (l : Batch C) (b : Bits)

theorem part_pw (p : Vertex C) :
    Tendsto (fun n => l.part b n p) atTop (𝓝 ((0 : Y C) p)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons r l ih =>
    simp only [part_cons,Y.add_apply]
    simpa using (r.part_pw b p).add ih

theorem actual_pw (p : Vertex C) :
    Tendsto (fun n => l.actual b n p) atTop (𝓝 ((0 : Y C) p)) := by
  simpa only [actual,map_zero] using lift_pointwise (l.part_pw b) p

theorem actual_pos (n : ℕ) : 0 ≤ l.actual b n := lift_pos (l.part_pos _ _)

theorem actual_le (n : ℕ) : |l.actual b n| ≤ l.actual b 0 := by
  rw [abs_of_nonneg (l.actual_pos b n)]
  exact lift_mono (l.part_anti b (Nat.zero_le _))

end Batch

namespace System

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}

theorem forbid (h : S.E.Acts S.F T M) (r : Request) (hr : r.M = M)
    (hz : ∀ b, r.probe.L b (lift (r.dst.v b)) = 0)
    (η : ℝ) (hη : 0 < η)
    (hl : ∀ b N, η ≤ r.probe.Λ b (M.op (r.src.actual b N))) : False := by
  obtain ⟨i,hi,he⟩ := exactOccurrence h r
  let y (n : ℕ) : Y Tgt := (T (S.input i n)).val
  have ht : Tendsto (fun n => r.probe.L (S.lab i) (y n)) atTop (𝓝 0) := by
    refine S.F.dominated _ (fun _ hx => r.probe.zero_U _ hx) _ (y 0)
      (fun n => (T (S.input i n)).property) (T (S.input i 0)).property
      (fun n => h.pos _ (S.input_pos i n)) ?_ ?_
    · intro n
      have hh := h.pos _ (sub_nonneg.mpr (S.input_le i n))
      rw [map_sub,sub_nonneg] at hh
      exact hh
    · intro j
      rcases lt_trichotomy j i with hj | rfl | hj
      · right
        have hh := S.past j i hj
        rw [hi,hr] at hh
        change Tendsto (fun n => read ((S.req j).dst.v (S.lab j)) (T (S.input i n)).val) atTop (𝓝 0)
        simpa only [he] using hh
      · left
        change r.probe.L _ (lift ((S.req _).dst.v _)) = _
        rw [hi]; exact hz _
      · left
        have hh := S.future i j hj
        rw [hi] at hh
        exact hh
  have hy : Tendsto (fun n => y n r.probe.s) atTop (𝓝 0) := by
    simp only [y,he]
    simpa only [map_zero,Y.zero_apply] using M.normal (r.src.actual (S.lab i)) 0
      (r.src.actual (S.lab i) 0) (r.src.actual_le _) (r.src.actual_pw _) r.probe.s
  have hh := r.probe.Λ_null (S.lab i) y ht hy
  exact hη.not_ge (ge_of_tendsto hh (Eventually.of_forall fun n => by
    unfold y; rw [he]; exact hl _ _))

end System
end BL.RK
