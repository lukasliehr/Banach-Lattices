import Lean_Code.RK.Request

/-! # Coloring a finite input block against a target row -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

theorem block_sum {C : Type} (x : Y C) (t : Vertex C) (F : Finset ℕ) :
    mask (rows t (F : Set ℕ)) x =
      ∑ n ∈ F, ∑ i : K n, x (child t n i) • atom (child t n i) := by
  ext p
  simp only [Y.sum_apply,Y.smul_apply,atom_apply]
  by_cases hp : p ∈ rows t (F : Set ℕ)
  · rw [mask_of_mem hp]
    obtain ⟨n,hn,i,rfl⟩ := hp
    rw [sum_eq_single_of_mem n hn]
    · simp [mul_ite]
    · intro m _ hmn
      apply sum_eq_zero
      intro j _
      rw [if_neg (fun h => hmn (child_inj h).2.1.symm),mul_zero]
  · rw [mask_of_notMem hp]
    symm
    exact sum_eq_zero fun n hn => sum_eq_zero fun i _ => by
      rw [if_neg (fun h => hp ⟨n,hn,i,h⟩),mul_zero]

theorem block_eval (M : Mat Src Tgt) (t : Vertex Src) (q : Vertex Tgt) (x : Y Src) (F : Finset ℕ) :
    M.op (mask (rows t (F : Set ℕ)) x) q =
      ∑ n ∈ F, ∑ i : K n, x (child t n i) * M.op (atom (child t n i)) q := by
  simp only [block_sum,map_sum,map_smul,Y.sum_apply,Y.smul_apply]

abbrev Color := Vertex Tgt → Bool

def valueAt (M : Mat Src Tgt) (t : Vertex Src) (s : Vertex Tgt) (l : ℕ) (c : Color)
    (n : ℕ) (i : K n) : ℝ :=
  if c (pi (child t n i)) then
    ∑ j : K l, if !(c (child s l j)) then M.off.op (atom (child t n i)) (child s l j) else 0
  else 0

theorem color_block (M : Mat Src Tgt) (t : Vertex Src) (a : Path) (s : Vertex Tgt)
    (F : Finset ℕ) (l : ℕ) :
    ∃ c : Color,
      (∑ j : K l, M.off.op (mask (rows t (F : Set ℕ)) (tile t a allBits)) (child s l j)) ≤
      4 * (∑ n ∈ F, ∑ i : K n, w a n i * valueAt M t s l c n i) := by
  let A := Σ n : ↥F, K n.val
  let p (i : A) := child t i.1.val i.2
  let q (j : K l) := child s l j
  let e (i : A) (j : K l) := w a i.1.val i.2 * M.off.op (atom (p i)) (q j)
  have he (i : A) (j : K l) (h : pi (p i) = q j) : e i j = 0 := by
    unfold e
    rw [← h,M.off_zero,mul_zero]
  obtain ⟨c,hc⟩ := redBlue (fun i => pi (p i)) q e he
  refine ⟨c,?_⟩
  have sumA (f : (n : ℕ) → K n → ℝ) :
      ∑ i : A, f i.1.val i.2 = ∑ n ∈ F, ∑ i : K n, f n i := by
    rw [Fintype.sum_sigma]
    exact sum_coe_sort F (fun n => ∑ i : K n, f n i)
  have hl (j : K l) : (∑ i : A, e i j) =
      M.off.op (mask (rows t (F : Set ℕ)) (tile t a allBits)) (child s l j) := by
    simp only [block_eval, full_here]
    exact sumA (fun n i => w a n i * M.off.op (atom (child t n i)) (q j))
  simp only [hl] at hc
  refine hc.trans_eq ?_
  congr 1
  rw [sum_comm,← sumA (fun n i => w a n i * valueAt M t s l c n i)]
  apply sum_congr rfl
  intro i _
  by_cases h : c (pi (p i)) = true
  · have hh : c (pi (child t i.1.val i.2)) = true := h
    simp only [h,true_and,e,valueAt,hh,if_true,mul_sum]
    apply sum_congr rfl
    intro j _
    cases hj : c (q j) <;> simp [q,p] at hj ⊢
  · have hh : c (pi (child t i.1.val i.2)) ≠ true := h
    simp only [h,valueAt,hh]; simp

structure OffData (M : Mat Src Tgt) (t : Vertex Src) (a : Path) where
  s : Vertex Tgt
  u : Win
  l : ℕ → ℕ
  η : ℝ
  unique : OneUse u
  inc : StrictMono l
  pos : 0 < η
  high : ∀ k n, n ∈ u k → level a ≤ n ∧ k ≤ n
  sep : ∀ k j, l k ∈ u j → k = j
  test : ∀ k, η ≤ ∑ i : K (l k),
    M.off.op (mask (rows t (u k : Set ℕ)) (tile t a allBits)) (child s (l k) i)

namespace OffData
variable {M : Mat Src Tgt} {t : Vertex Src} {a : Path}
variable (D : OffData M t a)

def c (k : ℕ) := (color_block M t a D.s (D.u k) (D.l k)).choose

def owner (n : ℕ) : ℕ := if h : ∃ k, n ∈ D.u k then h.choose else 0

theorem owner_eq {n k : ℕ} (h : n ∈ D.u k) : D.owner n = k := by
  rw [owner,dif_pos (show ∃ k, n ∈ D.u k from ⟨k,h⟩)]
  exact D.unique _ k n (Exists.choose_spec (show ∃ k, n ∈ D.u k from ⟨k,h⟩)) h

def probe : Probe := ⟨D.s,D.l,D.inc,fun k q => !(D.c k q)⟩

def r : Slot Src := ⟨t,a,D.u,D.unique,fun n i =>
  valueAt M t D.s (D.l (D.owner n)) (D.c (D.owner n)) n i,
  fun n i => D.c (D.owner n) (pi (child t n i))⟩

theorem r_score {k n} (hn : n ∈ D.u k) (i : K n) :
    D.r.scores n i = valueAt M t D.s (D.l k) (D.c k) n i := by
  change valueAt M t D.s (D.l (D.owner n)) (D.c (D.owner n)) n i = _
  rw [D.owner_eq hn]

theorem r_keep {k n} (hn : n ∈ D.u k) (i : K n) :
    D.r.keep n i = D.c k (pi (child t n i)) := by
  change D.c (D.owner n) _ = _
  rw [D.owner_eq hn]

theorem parent_score (k : ℕ) :
    D.η/4 ≤ ∑ n ∈ D.u k, ∑ i : K n, w a n i * D.r.scores n i := by
  apply (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mpr
  refine (D.test k).trans ((color_block M t a D.s (D.u k) (D.l k)).choose_spec.trans_eq ?_)
  congr 1
  apply sum_congr rfl
  intro n hn
  simp only [D.r_score hn]
  rfl

theorem score_eq (b : Bits) {k n : ℕ} (hn : n ∈ D.u k) (i : K n) :
    w (D.r.path b) n i * D.r.scores n i =
      D.r.v b (child t n i) * D.probe.eval k (M.off.op (atom (child t n i))) := by
  change _ = D.r.v b (child D.r.t n i) * _
  rw [Slot.v,tile_here,D.r_score hn,D.r_keep hn]
  simp only [valueAt,Probe.eval,probe]
  split <;> simp
  left; rfl

theorem child_score (b : Bits) (k) (hk : k ∈ Q5.Select.path b) :
    D.η/4 ≤ D.probe.eval k (M.off.op (mask (rows t (D.u k : Set ℕ)) (D.r.v b))) := by
  refine (D.parent_score k).trans ?_
  rw [block_sum]
  simp only [map_sum,map_smul,Probe.eval_sum,Probe.eval_smul]
  apply Finset.sum_le_sum
  intro n hn
  have hsel : n ∈ chosen D.u b := ⟨k,hk,hn⟩
  refine (score a (chosen D.u b) D.r.scores b n hsel (D.high k n hn).1).trans_eq ?_
  exact sum_congr rfl fun i _ => D.score_eq b hn i

theorem own_zero (b : Bits) (k) :
    D.probe.eval k (D.r.target.v b) = 0 := by
  unfold Probe.eval
  apply sum_eq_zero
  intro i _
  split
  change K (D.l k) at i
  · next hh =>
    change (!(D.c k (child D.s (D.l k) i))) = true at hh
    by_cases hs : D.s = pi t
    · change D.r.target.v b (child D.s (D.l k) i) = 0
      rw [hs] at hh ⊢
      by_cases hm : D.l k ∈ chosen D.u b
      · obtain ⟨j,_,hj⟩ := hm
        have hkj := D.sep k j hj
        have he : D.owner (D.l k) = k := (D.owner_eq hj).trans hkj.symm
        have hn : D.c k (child (pi t) (D.l k) i) = false := by simpa using hh
        change tile (pi t) (D.r.path b) D.r.keep (child (pi t) (D.l k) i) = 0
        rw [tile_here]
        change (if D.c (D.owner (D.l k)) (pi (child t (D.l k) i)) then _ else _) = _
        rw [he,pi_child,hn]; rfl
      · exact D.r.target.off b (D.l k) hm i
    · exact (D.r.target.strip b).on.off hs _ _
  · rfl

theorem ne (b : Bits) : D.r.target.v b ∉ raw Tgt := by
  intro h
  have he : Tendsto (rowSum (D.r.v b) t) atTop (𝓝 0) := by
    have hh := raw_row_null h (pi t)
    have eq : rowSum (D.r.v b) t = rowSum (D.r.target.v b) (pi t) := by
      funext n
      simp only [rowSum,Slot.v,Slot.target,r,tile_here]
      rfl
    rwa [eq]
  have hl : Tendsto (fun k => mask (rows t (D.u k : Set ℕ)) (D.r.v b)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (half_pos hε)))
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_trans _ ((D.r.strip b).on.tail_norm N (half_pos hε).le (fun n hn => (hN n hn).le))
    apply norm_le_norm_of_abs_le_abs
    rw [Y.le_def]
    intro p
    rw [Y.abs_apply,Y.abs_apply]
    by_cases hp : p ∈ rows t (D.u k : Set ℕ)
    · rw [mask_of_mem hp]
      obtain ⟨n,hn,i,rfl⟩ := hp
      have hh := hk.trans (D.high k n hn).2
      rw [show D.r.t = t from rfl,tail_child,if_pos hh]
    · rw [mask_of_notMem hp,abs_zero]
      exact abs_nonneg _
  have ht := ((M.off.op.continuous.tendsto _).comp hl).norm
  rw [map_zero,norm_zero] at ht
  have hlt : 0 < D.η/4 := div_pos D.pos (by norm_num)
  obtain ⟨n,hn⟩ := ((ht.comp (sample_inc b).tendsto_atTop).eventually (gt_mem_nhds hlt)).exists
  have hc := D.child_score b (sampleIndices b n) (sample_mem b n)
  exact hn.not_ge (hc.trans ((le_abs_self _).trans ((D.probe.eval_le _ _).trans (row_le ..))))

end OffData
end BL.RK
