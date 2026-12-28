import Lean_Code.AM.Selection.Records
import Lean_Code.AM.Selection.Exceptions

/-! # Removing the common coordinate limit from a scalar test -/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

/-- The diagonal converges to a nonzero vector even after the common
summable limit row has been subtracted. -/
structure Prepared (t : Test) (ξ : Branch) where
  r : ℕ → ℕ
  inc : StrictMono r
  sub : ∀ n, r n ∈ path ξ
  u : Row
  summ : Summable fun l => ‖u l‖
  z : V
  ne : z ≠ 0
  bounded : Bounded (fun n => t.a (r n) - u) (2 * t.M)
  null : ∀ l, Tendsto (fun n => (t.a (r n) - u) l) atTop (𝓝 0)
  diag : Tendsto (fun n => (t.a (r n) - u) (r n)) atTop (𝓝 z)

theorem prepare (t : Test) (ξ : Branch) : Nonempty (Prepared t ξ) := by
  obtain ⟨p,hp,hpξ⟩ := path_sequence ξ
  let g (n : ℕ) (i : Option ℕ) := t.a (p n) (i.getD (p n))
  obtain ⟨q,b,hq,hb⟩ := diagonal g (M := t.M) (fun n i => t.rows.coord _ _)
  let r := p ∘ q
  have hr : StrictMono r := hp.comp hq
  let u (l : ℕ) := b (some l)
  have hu (l : ℕ) : Tendsto (fun n => t.a (r n) l) atTop (𝓝 (u l)) := hb (some l)
  have hd : Tendsto (fun n => t.a (r n) (r n)) atTop (𝓝 (b none)) := hb none
  have hδ : t.δ ≤ ‖b none‖ := by
    refine ge_of_tendsto' hd.norm fun n => (t.diag (r n)).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  have hn : b none ≠ 0 := norm_pos_iff.mp (t.pos.trans_le hδ)
  obtain ⟨hs,herr⟩ := limit_subtract (t.rows.reindex r) hu
  refine ⟨⟨r, hr, fun n => hpξ (q n), u, hs, b none, hn, herr, ?_, ?_⟩⟩
  · intro l
    simpa only [Pi.sub_apply, sub_self] using
      (hu l).sub (tendsto_const_nhds (x := u l))
  · simpa only [Pi.sub_apply, sub_zero, Function.comp_apply] using
      hd.sub (hs.of_norm.tendsto_atTop_zero.comp hr.tendsto_atTop)

namespace Prepared

variable {t : Test} {ξ : Branch} (P : Prepared t ξ)

def err (n : ℕ) : Row := t.a (P.r n) - P.u

def thin (r : ℕ → ℕ) (hr : StrictMono r) : Prepared t ξ where
  r := P.r ∘ r
  inc := P.inc.comp hr
  sub := fun n => P.sub (r n)
  u := P.u
  summ := P.summ
  z := P.z
  ne := P.ne
  bounded := P.bounded.reindex r
  null := fun l => (P.null l).comp hr.tendsto_atTop
  diag := P.diag.comp hr.tendsto_atTop

theorem restore {y : Row} {R : ℝ} (hy : ∀ l, ‖y l‖ ≤ R) {L : ℝ}
    (h : Tendsto (fun n => pairing (P.err n) y) atTop (𝓝 L)) :
    Tendsto (fun n => pairing (t.a (P.r n)) y) atTop (𝓝 (pairing P.u y + L)) := by
  refine ((tendsto_const_nhds (x := pairing P.u y)).add h).congr' (Eventually.of_forall ?_)
  intro n
  rw [err, pair_sub (t.rows.summ _) P.summ hy, add_sub_cancel]

theorem c0 (y : Row) (hy : Tendsto y atTop (𝓝 0)) :
    HasLimit (fun n => pairing (t.a (P.r n)) y) := by
  obtain ⟨R,hR⟩ := hy.cauchySeq.isBounded_range.exists_norm_le
  exact ⟨_, P.restore (fun l => hR _ (mem_range_self l)) (c0_limit P.bounded P.null hy)⟩

/-- Resolve all exceptional past rows and all scalar observations with
one more countable compactness argument. -/
theorem past_limits (H : Set Branch) (hc : H.Countable) (past : Branch → Row)
    (hy : ∀ η l, ‖past η l‖ ≤ 1) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ k, HasLimit fun n => t.b (P.r (r n)) k) ∧
      ∀ η ∈ H, HasLimit fun n => pairing (t.a (P.r (r n))) (past η) := by
  let _ := hc.to_subtype
  let g (n : ℕ) : ℕ ⊕ H → ℝ :=
    Sum.elim (t.b (P.r n)) (fun η => pairing (t.a (P.r n)) (past η.val))
  have hg (n : ℕ) (i : ℕ ⊕ H) : ‖g n i‖ ≤ 2 * t.M := by
    rw [Real.norm_eq_abs]
    cases i with
    | inl k =>
      exact (t.obs (P.r n) k).trans (by linarith [t.rows.nonneg])
    | inr η =>
      exact (pair_bound (t.rows.summ _) (hy η.val)).trans
        (mul_le_mul_of_nonneg_left (t.rows.total _) (by norm_num))
  obtain ⟨r,b,hr,hb⟩ := diagonal g hg
  exact ⟨r, hr, fun k => ⟨_, hb (.inl k)⟩, fun η hη => ⟨_, hb (.inr ⟨η,hη⟩)⟩⟩

end Prepared
end BL.Q5.Select
