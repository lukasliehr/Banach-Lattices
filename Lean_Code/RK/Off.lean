import Lean_Code.RK.Forbid
import Lean_Code.RK.Red
import Lean_Code.RK.Extract

/-! # Vanishing of the off-diagonal row tails -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

theorem hit_name (c : Src) : ∃ j : Fin 2, c = 0 ∨ c = j.succ := by
  fin_cases c
  · exact ⟨0,.inl rfl⟩
  · exact ⟨0,.inr rfl⟩
  · exact ⟨1,.inr rfl⟩

namespace OffData

variable {M : Mat Src Tgt} {t : Vertex Src} {a : Path}
variable (D : OffData M t a)

def request : Request where
  src := [D.r]
  dst := [D.r.target]
  M := M
  probe := D.probe
  ne b := by simpa using D.ne b
  copy j b := by
    simp only [Batch.v_cons,Batch.v_nil,add_zero,Slot.proj_v]
    split <;> simp
  hit b := by
    obtain ⟨j,hj⟩ := hit_name D.r.t.1
    exact ⟨j,by simp [Slot.proj_v,hj]⟩

theorem killed (b : Bits) : D.probe.L b (lift (D.request.dst.v b)) = 0 := by
  have he : D.request.dst.v b = D.r.target.v b := by simp [request]
  rw [he]
  apply tendsto_nhds_unique (D.probe.limit_L _ _)
  simp only [delta_lift, D.own_zero]
  exact tendsto_const_nhds

theorem block_le (b : Bits) (N k : ℕ) (hk : N ≤ k) :
    mask (rows t (D.u k : Set ℕ)) (D.r.v b) ≤ D.request.src.actual b N := by
  have he : D.request.src.actual b N = lift (D.r.part b N) := by
    simp [request,Batch.actual]
  rw [he]
  refine le_trans ?_ (le_lift (D.r.part_pos b N))
  rw [Y.le_def]
  intro p
  by_cases hp : p ∈ rows t (D.u k : Set ℕ)
  · rw [mask_of_mem hp]
    obtain ⟨n,hn,i,rfl⟩ := hp
    change D.r.v b (child D.r.t n i) ≤ tail D.r.t N (D.r.v b) (child D.r.t n i)
    rw [tail_child,if_pos (hk.trans (D.high k n hn).2)]
  · rw [mask_of_notMem hp]
    exact Y.nonneg.mp (D.r.part_pos b N) p

theorem lower (b : Bits) (N) :
    D.η/4 ≤ D.probe.Λ b (M.op (D.request.src.actual b N)) := by
  apply ge_of_tendsto (D.probe.limit _ _)
  filter_upwards [branch_mem b,(eventually_ge_atTop N).filter_mono (branch_le b)] with k hm hk
  exact (D.child_score b k hm).trans (D.probe.eval_mono k
    ((M.off_le (mask_nonneg _ (D.r.pos b))).trans (M.mono (D.block_le b N k hk))))

end OffData

namespace System

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}

theorem off (h : S.E.Acts S.F T M) {t : Vertex Src} {a : Path} {x : Y Src}
    (hx : Strip t a x) {g : S.E.X} (hg : x ≤ g.val) :
    Tendsto (fun n => M.off.op (tail t n x)) atTop (𝓝 0) := by
  by_contra ht
  have hb : M.off.op x ≤ (T g).val :=
    (M.off_le hx.pos).trans ((M.mono hg).trans (h.lower g (hx.pos.trans hg)))
  obtain ⟨s,u,l,η,hu,hl,hη,hh,hs,hk⟩ :=
    extractOff M t a x _ hx (S.F.isTight (T g).property) hb ht
  let D : OffData M t a := ⟨s,u,l,η,hu,hl,hη,hh,hs,hk⟩
  exact forbid h D.request rfl D.killed (η/4) (div_pos hη (by norm_num)) D.lower

theorem offSlot (h : S.E.Acts S.F T M) (i : Rank) (r : Slot Src)
    (hr : r ∈ (S.req i).src) :
    Tendsto (fun n => M.off.op (r.part (S.lab i) n)) atTop (𝓝 0) := by
  let g : S.E.X := ⟨S.E.gen i,S.E.gen_space i⟩
  exact off h (r.strip _) (g := g)
    (((S.req i).src.member_le _ hr).trans (le_lift (Batch.pos _ _)))

theorem offRoot (h : S.E.Acts S.F T M) (p : Vertex Src) :
    Tendsto (fun n => M.off.op (tail p n (shift (atom p)))) atTop (𝓝 0) :=
  off h (Strip.initial p) (g := ⟨root p,S.E.U_space (root_U p)⟩)
    ((le_lift (shift_pos (atom_nonneg p))).trans (shift_atom_le p))

end System
end BL.RK
