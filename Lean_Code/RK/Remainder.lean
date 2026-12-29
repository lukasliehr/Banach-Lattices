import Lean_Code.RK.Mixed

/-! # Subtracting the coordinate maps leaves a summable positive matrix -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

theorem proj_on {t : Vertex Src} {x : Y Src} (h : OnRows t x) (j : Fin 2) :
    OnRows (pi t) (proj j x) := by
  intro q hq
  rw [proj_apply]
  apply h
  rintro ⟨n,_,i,hi⟩
  have he := congrArg pi hi
  rw [pi_pick,pi_child] at he
  exact hq ⟨n,mem_univ _,i,he⟩

theorem proj_here {t : Vertex Src} {x : Y Src} (h : OnRows t x) (j : Fin 2)
    (n : ℕ) (i : K n) : proj j x (child (pi t) n i) =
      if t.1 = 0 ∨ t.1 = j.succ then x (child t n i) else 0 := by
  rw [proj_apply,pick_child]
  split
  · next ht => rw [(pick_pi_iff _ _).mpr ht]
  · next ht => exact h.off (fun he => ht ((pick_pi_iff _ _).mp he)) _ _

def combo (c : Src → ℝ) : Y Src →L[ℝ] Y Tgt := c 1 • proj 0 + c 2 • proj 1

variable {c : Src → ℝ}

theorem combo_normal (c : Src → ℝ) : Normal (combo c) := by
  intro ι l f x y hb ht q
  exact ((ht (pick 0 q)).const_mul (c 1)).add ((ht (pick 1 q)).const_mul (c 2))

theorem combo_apply (c : Src → ℝ) (x : Y Src) : combo c x = c 1 • proj 0 x + c 2 • proj 1 x :=
  rfl

theorem combo_atom (hr : c 0 = c 1 + c 2) (p : Vertex Src) :
    combo c (atom p) = c p.1 • atom (pi p) := by
  rw [combo_apply,proj_atom,proj_atom]
  have hv : ∀ r : Src, r = 0 ∨ r = 1 ∨ r = 2 := by decide
  rcases hv p.1 with h|h|h <;> simp +decide [h,hr,add_smul]

theorem combo_row (hr : c 0 = c 1 + c 2) {t : Vertex Src} {x : Y Src}
    (h : OnRows t x) (n) (i : K n) :
    combo c x (child (pi t) n i) = c t.1 * x (child t n i) := by
  rw [combo_apply,Y.add_apply,Y.smul_apply,Y.smul_apply,proj_here h,proj_here h]
  have hv : ∀ r : Src, r = 0 ∨ r = 1 ∨ r = 2 := by decide
  rcases hv t.1 with h'|h'|h' <;> simp +decide [h',hr,add_mul]

theorem combo_on (c : Src → ℝ) {t : Vertex Src} {x : Y Src} (h : OnRows t x) :
    OnRows (pi t) (combo c x) := by
  intro q hq
  rw [combo_apply,Y.add_apply,Y.smul_apply,Y.smul_apply,proj_on h 0 q hq,proj_on h 1 q hq]
  simp

namespace Mat

variable {M : Mat Src Tgt}

theorem error_limit (hc : Centers M c) (hr : c 0 = c 1 + c 2)
    {t : Vertex Src} {a : Path} {x : Y Src} (hx : Strip t a x) :
    Tendsto (fun n => M.diagOp (tail t n x) - combo c (tail t n x)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hc t a).eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop N] with n hn
  let z := tail t n x
  have hs : Strip t a z := hx.tail n
  have ho : OnRows (pi t) (M.diagOp z - combo c z) := by
    intro q hq
    rw [Y.sub_apply,M.diag_rows hs.on _ hq,combo_on c hs.on _ hq,sub_zero]
  rw [dist_zero_right]
  refine (ho.norm (half_pos he).le (fun m => ?_)).trans_lt (half_lt_self he)
  by_cases hm : n ≤ m
  · refine le_trans ?_ (hN m (hn.trans hm)).le
    apply Finset.sum_le_sum
    intro i _
    rw [Y.sub_apply,M.diag_child hs.on,combo_row hr hs.on,← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hs.abs_le m i) (abs_nonneg _)
  · have hh (i : K m) : z (child t m i) = 0 := by
      rw [show z = tail t n x from rfl,tail_child,if_neg hm]
    simpa only [rowSum,Y.sub_apply,M.diag_child hs.on,combo_row hr hs.on,hh,mul_zero,
      sub_zero,abs_zero,sum_const_zero] using (half_pos he).le

theorem remainder (hc : Centers M c) (hr : c 0 = c 1 + c 2)
    (hl : ∀ t : Vertex Src, c t.1 ≤ M.diag t) :
    ∃ B : Mat Src Tgt, (∀ x, M.op x = c 1 • proj 0 x + c 2 • proj 1 x + B.op x) ∧
      ∀ {t : Vertex Src} {a : Path} {x : Y Src}, Strip t a x →
        Tendsto (fun n => M.off.op (tail t n x)) atTop (𝓝 0) →
        Tendsto (fun n => B.op (tail t n x)) atTop (𝓝 0) := by
  let L := M.op - combo c
  have hn : Normal L := Y.Normal.sub M.normal (combo_normal c)
  have hp (p : Vertex Src) : 0 ≤ L (atom p) := by
    have hh : L (atom p) = M.off.op (atom p) + (M.diag p - c p.1) • atom (pi p) := by
      change M.op _ - combo c _ = _
      rw [combo_atom hr,sub_smul,← M.diag_atom]
      abel
    rw [hh]
    exact add_nonneg (M.off.pos (atom_nonneg p)) (smul_nonneg (sub_nonneg.mpr (hl p)) (atom_nonneg _))
  let B : Mat Src Tgt := ⟨L,fun {_} => hn.pos hp,hn⟩
  refine ⟨B,fun x => ?_,fun {t a x} hx ht => ?_⟩
  · change M.op x = combo c x + (M.op x - combo c x)
    exact (add_sub_cancel _ _).symm
  · have hh := ht.add (error_limit hc hr hx)
    rw [add_zero] at hh
    refine hh.congr fun n => ?_
    change M.off.op _ + (M.op _ - M.off.op _ - combo c _) = M.op _ - combo c _
    abel

end Mat
end BL.RK
