import Lean_Code.RK.Tile

/-! # Finite witnesses for persistent off-diagonal mass

The tight majorant localizes large rows to finitely many parents.
Pointwise convergence rules out any fixed row and the finite windows
can then be separated in the two row indices simultaneously.
-/

open Filter Topology Set
noncomputable section
namespace BL.RK

open Y

namespace Extract

theorem large (z : ℕ → Y Tgt) (y : Y Tgt) (hy : Tight y) (hn : ∀ i, 0 ≤ z i)
    (hle : ∀ i, z i ≤ y) (hp : ∀ q, Tendsto (fun n => z n q) atTop (𝓝 0))
    (h : ¬Tendsto z atTop (𝓝 0)) :
    ∃ (s : Vertex Tgt) (δ : ℝ), 0 < δ ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ l : ℕ, δ < rowSum (z n) s l := by
  by_contra! h'
  apply h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨S,hS,hh⟩ := hy _ (half_pos he)
  have hu : ∀ᶠ i in atTop, ∀ s ∈ S, |z i s| < ε/2 ∧ ∀ l, rowSum (z i) s l ≤ ε/2 := by
    refine hS.eventually_all.mpr fun s _ => ?_
    obtain ⟨N,hN⟩ := h' s _ (half_pos he)
    have ht := (hp s).abs
    rw [abs_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos he)),eventually_ge_atTop N] with n hh hn
    exact ⟨hh,hN n hn⟩
  filter_upwards [hu] with i hi
  have ha (p) : |z i p| ≤ |y p| := by
    rw [abs_of_nonneg (Y.nonneg.mp (hn i) p)]
    exact (Y.le_def.mp (hle i) p).trans (le_abs_self _)
  rw [dist_zero_right]
  refine lt_of_le_of_lt (Y.norm_le ⟨(half_pos he).le,fun p => ?_,fun p l => ?_⟩) (half_lt_self he)
  · by_cases h : p ∈ S
    · exact (hi p h).1.le
    · exact (ha _).trans (hh p h).1.le
  · by_cases h : p ∈ S
    · exact (hi p h).2 l
    · exact (rowSum_mono ha p l).trans ((hh p h).2 l).le

theorem row_vanish (z : ℕ → Y Tgt) (hp : ∀ q, Tendsto (fun n => z n q) atTop (𝓝 0))
    (s : Vertex Tgt) (l : ℕ) : Tendsto (fun n => rowSum (z n) s l) atTop (𝓝 0) := by
  simpa only [rowSum,abs_zero,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (K l)) fun i _ => (hp (child s l i)).abs

theorem window {t : Vertex Src} {a : Path} {x : Y Src} (hx : Strip t a x) {k m : ℕ} (hm : k ≤ m) :
    tail t k x - tail t m x ≤ mask (rows t (Finset.Ico k m : Set ℕ)) (tile t a allBits) := by
  classical
  rw [Y.le_def]
  intro p
  rw [Y.sub_apply,mask_apply]
  by_cases hp : p ∈ rows t univ
  · obtain ⟨n,_,i,rfl⟩ := hp
    simp only [tail_child,child_rows,true_and, Finset.mem_coe, Finset.mem_Ico,full_here]
    split_ifs with h h' h'' <;> first | omega | simp [hx.le n i]
  · rw [hx.on.tail k _ hp,hx.on.tail m _ hp,sub_self]
    split
    · exact Y.nonneg.mp (tile_strip ..).pos _
    · exact le_rfl


theorem select (a : Path) (P : Finset ℕ → ℕ → Prop)
    (h : ∀ N : ℕ, ∃ l k m, N ≤ l ∧ N ≤ k ∧ P (Finset.Ico k m) l) :
    ∃ (u : Win) (l : ℕ → ℕ), OneUse u ∧ StrictMono l ∧
      (∀ k n, n ∈ u k → level a ≤ n ∧ k ≤ n) ∧ (∀ k j, l k ∈ u j → k = j) ∧ ∀ k, P (u k) (l k) := by
  let Q (x : ℕ × ℕ × ℕ) := level a ≤ x.2.1 ∧ P (Finset.Ico x.2.1 x.2.2) x.1
  let R (x y : ℕ × ℕ × ℕ) := max x.1 (max x.2.1 x.2.2) < min y.1 y.2.1
  have st (w : Finset (ℕ × ℕ × ℕ)) (_ : ∀ x ∈ w, Q x) : ∃ y, Q y ∧ ∀ x ∈ w, R x y := by
    let B (x : ℕ × ℕ × ℕ) := max x.1 (max x.2.1 x.2.2)
    obtain ⟨l,k,m,hl,hk,hh⟩ := h (max (w.sup B + 1) (level a))
    refine ⟨(l,k,m),⟨le_of_max_le_right hk,hh⟩,fun x hx => ?_⟩
    exact (Nat.lt_succ_of_le (Finset.le_sup (f := B) hx)).trans_le
      (le_min (le_of_max_le_left hl) (le_of_max_le_left hk))
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists Q R st
  unfold R at hr
  have hmono : StrictMono (fun k => (f k).2.1) :=
    fun i j h => by have := hr i j h; dsimp; omega
  refine ⟨fun i => Finset.Ico (f i).2.1 (f i).2.2, fun i => (f i).1,?_,?_,?_,?_,fun i => (hf i).2⟩
  · intro i j n hi hj
    rw [Finset.mem_Ico] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · have := hr i j h; omega
    · exact h
    · have := hr j i h; omega
  · intro i j h
    have := hr i j h
    dsimp; omega
  · intro i n hn
    have he := (Finset.mem_Ico.mp hn).1
    exact ⟨(hf i).1.trans he,(hmono.id_le i).trans he⟩
  · intro i j hi
    rw [Finset.mem_Ico] at hi
    dsimp only at hi
    rcases lt_trichotomy i j with h|h|h
    · have := hr i j h; omega
    · exact h
    · have := hr j i h; omega

end Extract

theorem extractOff (M : Mat Src Tgt) (t : Vertex Src) (a : Path) (x : Y Src) (y : Y Tgt)
    (hx : Strip t a x) (hy : Y.Tight y) (hb : M.off.op x ≤ y)
    (h : ¬Tendsto (fun N => M.off.op (Y.tail t N x)) atTop (𝓝 0)) :
    ∃ (s : Vertex Tgt) (u : Win) (l : ℕ → ℕ) (η : ℝ),
      OneUse u ∧ StrictMono l ∧ 0 < η ∧
      (∀ k n, n ∈ u k → level a ≤ n ∧ k ≤ n) ∧
      (∀ k j, l k ∈ u j → k = j) ∧
      ∀ k, η ≤ ∑ i : K (l k),
        M.off.op (Y.mask (rows t (u k : Set ℕ)) (tile t a allBits)) (child s (l k) i) := by
  let z (n : ℕ) := M.off.op (Y.tail t n x)
  have hn (n) : 0 ≤ z n := M.off.pos (tail_pos _ _ hx.pos)
  have hle (n) : z n ≤ y := (M.off.mono (tail_le _ _ hx.pos)).trans hb
  have hp (q) : Tendsto (fun n => z n q) atTop (𝓝 0) := by
    have hh := M.off.normal (l := atTop) (fun n : ℕ => Y.tail t n x) 0 x
      (fun i => (abs_of_nonneg (tail_pos _ _ hx.pos)).le.trans (tail_le _ _ hx.pos))
      (tail_limit hx.on) q
    simpa only [map_zero,Y.zero_apply] using hh
  obtain ⟨s,δ,hδ,hs⟩ := Extract.large z y hy hn hle hp h
  let P (u : Finset ℕ) (l : ℕ) := δ/2 ≤ ∑ i : K l,
      M.off.op (Y.mask (rows t (u : Set ℕ)) (tile t a allBits)) (child s l i)
  have hsel (N : ℕ) : ∃ l k m, N ≤ l ∧ N ≤ k ∧ P (Finset.Ico k m) l := by
    have ht : ∀ᶠ n in atTop, ∀ l ∈ Finset.range N, rowSum (z n) s l < δ :=
      (Finset.range N).eventually_all.mpr fun l _ =>
        (Extract.row_vanish z hp s l).eventually (gt_mem_nhds hδ)
    obtain ⟨L,hL⟩ := eventually_atTop.mp ht
    obtain ⟨k,hk,l,hl⟩ := hs (max N L)
    have hnl : N ≤ l := le_of_not_gt fun he =>
      hl.not_ge (hL k (le_of_max_le_right hk) l (Finset.mem_range.mpr he)).le
    obtain ⟨m,hm,hu⟩ := ((eventually_ge_atTop k).and
      ((Extract.row_vanish z hp s l).eventually (gt_mem_nhds (half_pos hδ)))).exists
    let B := M.off.op (mask (rows t (Finset.Ico k m : Set ℕ)) (tile t a allBits))
    have hg : z k ≤ B + z m := by
      rw [← sub_le_iff_le_add]
      exact (map_sub M.off.op _ _).symm.le.trans (M.off.mono (Extract.window hx hm))
    have hval (i : K l) : |z k (child s l i)| ≤ B (child s l i) + |z m (child s l i)| := by
      rw [abs_of_nonneg (Y.nonneg.mp (hn k) _),abs_of_nonneg (Y.nonneg.mp (hn m) _)]
      exact Y.le_def.mp hg _
    have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => hval i
    rw [Finset.sum_add_distrib] at hv
    change rowSum (z m) s l < δ/2 at hu
    refine ⟨l,k,m,hnl,le_of_max_le_left hk,?_⟩
    change δ/2 ≤ ∑ i : K l, B (child s l i)
    unfold rowSum at hu hl
    linarith
  obtain ⟨u,l,h1,h2,h3,h4,h5⟩ := Extract.select a P hsel
  exact ⟨s,u,l,δ/2,h1,h2,half_pos hδ,h3,h4,h5⟩

end BL.RK
