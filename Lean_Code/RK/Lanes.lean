import Lean_Code.RK.Diagonal
import Lean_Code.RK.Cluster

/-! # A request detecting two separated sets of diagonal values -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section

namespace BL.RK

open Y

theorem late {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (h : ¬Tendsto f atTop (𝓝 0)) (L : ℕ) :
    ∃ (δ : ℝ) (g : ℕ → ℕ), 0 < δ ∧ ∀ n, n < g n ∧ L ≤ g n ∧ δ ≤ f (g n) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨δ,hδ,he⟩ := h
  choose g h₁ h₂ using fun n => he (max (n+1) L)
  refine ⟨δ,g,hδ,fun n => ⟨(le_max_left ..).trans (h₁ n), (le_max_right ..).trans (h₁ n),?_⟩⟩
  simpa [Real.dist_eq,abs_of_nonneg (hf _)] using h₂ n

theorem alternate (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h : ¬Tendsto f atTop (𝓝 0)) (k : ¬Tendsto g atTop (𝓝 0)) (a b : ℕ) :
    ∃ (δ : ℝ) (u v : ℕ → ℕ), 0 < δ ∧ StrictMono u ∧ StrictMono v ∧
      (∀ i, a ≤ u i ∧ δ ≤ f (u i)) ∧ (∀ i, b ≤ v i ∧ δ ≤ g (v i)) ∧
      (∀ i j, u i ≠ v j) := by
  obtain ⟨d,r,hd,hr⟩ := late hf h a
  obtain ⟨e,s,he,hs⟩ := late hg k b
  let u := fun n : ℕ => (r ∘ s)^[n] (r 0)
  let v := s ∘ u
  have huv (i) : u i < v i := (hs _).1
  have hu (i) : u (i+1) = r (v i) := Function.iterate_succ_apply' _ _ _
  have hvu (i) : v i < u (i+1) := by rw [hu]; exact (hr _).1
  have hm : StrictMono u := strictMono_nat_of_lt_succ fun i => (huv i).trans (hvu i)
  refine ⟨min d e,u,v,lt_min hd he,hm,strictMono_nat_of_lt_succ fun i =>
    (hvu i).trans (huv _),?_,?_,?_⟩
  · intro i
    have ht (n) : a ≤ r n ∧ min d e ≤ f (r n) :=
      ⟨(hr n).2.1,(min_le_left _ _).trans (hr n).2.2⟩
    cases i with
    | zero => exact ht _
    | succ i => rw [hu]; exact ht _
  · intro i
    exact ⟨(hs _).2.1,(min_le_right _ _).trans (hs _).2.2⟩
  · intro i j
    rcases le_or_gt i j with hij | hij
    · exact ((hm.monotone hij).trans_lt (huv j)).ne
    · exact ((hvu j).trans_le (hm.monotone hij)).ne'

def singletonWin (u : ℕ → ℕ) : Win := fun k => {u k}

theorem oneUse_single {u : ℕ → ℕ} (h : StrictMono u) : OneUse (singletonWin u) := by
  intro i j n hi hj
  apply h.injective
  exact (Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)

def trivialProbe : Probe := ⟨(0,[]),id,strictMono_id,fun _ _ => false⟩

structure Lane (M : Mat Src Tgt) (t : Vertex Src) (S : Set ℝ) (δ : ℝ) where
  a : Path
  u : ℕ → ℕ
  inc : StrictMono u
  pos : 0 < δ
  high : ∀ i, level a ≤ u i ∧ δ ≤ avg M.diag t a S (u i)

namespace Lane

variable {M : Mat Src Tgt} {t s : Vertex Src} {S T : Set ℝ} {δ : ℝ}
variable (D : Lane M t S δ) (E : Lane M s T δ)

def scores : Scores := fun n i => if M.diag (child t n i) ∈ S then 1 else 0

def r : Slot Src :=
  ⟨t,D.a,singletonWin D.u,oneUse_single D.inc,scores (M := M) (t := t) (S := S),allBits⟩

theorem score_eq (a : Path) (n) :
    (∑ i : K n, w a n i * D.r.scores n i) = avg M.diag t a S n := by
  simp [r,scores,avg,mul_ite]

theorem selected (b : Bits) (k) (hk : k ∈ Q5.Select.path b) :
    δ ≤ avg M.diag t (D.r.path b) S (D.u k) := by
  rw [← D.score_eq]
  have he := (D.high k).2
  rw [← D.score_eq] at he
  exact he.trans (score _ (chosen D.r.win b) D.r.scores b _ ⟨k,hk,Finset.mem_singleton_self _⟩
    (D.high k).1)

theorem target_value (b : Bits) (n) (i : K n) :
    D.r.target.v b (child (pi t) n i) = w (D.r.path b) n i :=
  full_here _ _ _ _

theorem value (b : Bits) (n) (i : K n) :
    D.r.v b (child t n i) = w (D.r.path b) n i :=
  full_here _ _ _ _

theorem ne (b : Bits) : D.r.target.v b ∉ raw Tgt := by
  intro h
  have ht := (raw_row_null h (pi t)).comp (D.inc.comp (sample_inc b)).tendsto_atTop
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds D.pos)).exists
  apply hk.not_ge
  refine (D.selected b _ (sample_mem b k)).trans ?_
  apply sum_le_sum
  intro i _
  rw [D.target_value]
  split
  · exact le_abs_self _
  · exact abs_nonneg _

theorem copy (j : Fin 2) (b : Bits) :
    proj j (D.r.v b) = if t.1 = 0 ∨ t.1 = j.succ then D.r.target.v b else 0 :=
  D.r.proj_v j b

def request (he : t.1 = s.1) : Request where
  src := [D.r,E.r]
  dst := [D.r.target,E.r.target]
  M := M
  probe := trivialProbe
  ne b := by
    intro h
    apply D.ne b
    apply raw_between h (D.r.target.pos _)
    simp only [Batch.v_cons,Batch.v_nil,add_zero]
    exact le_add_of_nonneg_right (E.r.target.pos _)
  copy j b := by
    simp only [Batch.v_cons,Batch.v_nil,add_zero,map_add,D.copy,E.copy,he]
    split <;> simp
  hit b := by
    obtain ⟨j,hj⟩ := hit_name s.1
    exact ⟨j,by simp [D.copy,E.copy,he,hj]⟩

theorem absent (h : ∀ i j, D.u i ≠ E.u j) (b : Bits) (k : ℕ) :
    D.u k ∉ chosen E.r.win b := by
  rintro ⟨j,_,hj⟩
  exact h k j (Finset.mem_singleton.mp hj)

theorem target_absent (h : ∀ i j, D.u i ≠ E.u j) (b : Bits) (k : ℕ) (i : K (D.u k)) :
    E.r.target.v b (child (pi t) (D.u k) i) = 0 := by
  by_cases hh : pi t = pi s
  · rw [hh]
    exact E.r.target.off b (D.u k) (D.absent E h b k) i
  · exact (E.r.target.strip b).on.off hh _ _

theorem diag_absent (h : ∀ i j, D.u i ≠ E.u j) (b : Bits) (k N : ℕ) (i : K (D.u k)) :
    M.diagOp (E.r.part b N) (child (pi t) (D.u k) i) = 0 := by
  by_cases hh : pi t = pi s
  · rw [hh]
    have hm : OnRows s (E.r.part b N) := E.r.part_on _ _
    rw [M.diag_child hm]
    exact mul_eq_zero_of_right _ (E.r.part_off b _ (D.absent E h b k) _ i)
  · exact (M.diag_rows (E.r.part_on b N)).off hh _ _

theorem diag_value (b : Bits) {N n : ℕ} (hn : N ≤ n) (i : K n) :
    M.diagOp (D.r.part b N) (child (pi t) n i) =
      M.diag (child t n i) * w (D.r.path b) n i := by
  rw [M.diag_child (show OnRows t (D.r.part b N) from D.r.part_on _ _)]
  rw [Slot.part,show D.r.t = t from rfl,tail_child,if_pos hn,D.value]

theorem clash (h : ∀ i j, D.u i ≠ E.u j) (b : Bits) (N : ℕ) (α μ : ℝ)
    (hu : 0 < μ) (hu' : μ ≤ 1) (hs : ∀ z ∈ S, μ ≤ |z-α|) :
    ¬∀ᶠ n in atTop,
      rowSum (mismatch (M.diagOp (D.r.part b N + E.r.part b N))
        (D.r.target.v b + E.r.target.v b) α) (pi t) n < μ * δ := by
  intro small
  have ht := (D.inc.comp (sample_inc b)).tendsto_atTop
  obtain ⟨j,hj,hj'⟩ := ((ht.eventually small).and (ht.eventually (eventually_ge_atTop N))).exists
  let k := sampleIndices b j
  have hk : k ∈ Q5.Select.path b := sample_mem b _
  have hn : N ≤ D.u k := hj'
  apply hj.not_ge
  refine (mul_le_mul_of_nonneg_left (D.selected b k hk) hu.le).trans ?_
  unfold avg
  rw [mul_sum]
  change _ ≤ rowSum _ _ (D.u k)
  apply sum_le_sum
  intro i _
  split
  · next hi =>
    rw [mismatch,Y.inf_apply,Y.abs_apply,Y.sub_apply,Y.smul_apply,map_add,
      Y.add_apply,Y.add_apply,D.target_absent E h,D.diag_absent E h,D.diag_value b hn,
      D.target_value,add_zero,add_zero,← sub_mul,abs_mul,abs_of_nonneg (w_nonneg _ _ _)]
    refine le_trans (le_min ?_ ?_) (le_abs_self _)
    · exact mul_le_mul_of_nonneg_right (hs _ hi) (w_nonneg _ _ _)
    · exact mul_le_of_le_one_left (w_nonneg _ _ _) hu'
  · rw [mul_zero]; exact abs_nonneg _

end Lane

namespace System

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}

theorem separated (h : S.E.Acts S.F T M) (t s : Vertex Src) (he : t.1 = s.1)
    (a b : Path) (p q : ℝ) (hpq : p < q) :
    Tendsto (avg M.diag t a (Set.Iic p)) atTop (𝓝 0) ∨
    Tendsto (avg M.diag s b (Set.Ici q)) atTop (𝓝 0) := by
  by_contra! hfail
  have hn (t : Vertex Src) (a : Path) (A : Set ℝ) (n) : 0 ≤ avg M.diag t a A n :=
    sum_nonneg fun _ _ => by split; exact w_nonneg _ _ _; exact le_rfl
  obtain ⟨δ,u,v,hδ,hu,hv,hu',hv',hd⟩ := alternate _ _ (hn _ _ _) (hn _ _ _)
    hfail.1 hfail.2 (level a) (level b)
  let D : Lane M t (Set.Iic p) δ := ⟨a,u,hu,hδ,hu'⟩
  let E : Lane M s (Set.Ici q) δ := ⟨b,v,hv,hδ,hv'⟩
  let μ := min 1 ((q-p)/2)
  have hμ : 0 < μ := lt_min zero_lt_one (half_pos (sub_pos.mpr hpq))
  have hμ' : μ ≤ 1 := min_le_left _ _
  have hμ'' : μ ≤ (q-p)/2 := min_le_right _ _
  obtain ⟨ξ,N,α,h₁,h₂⟩ := matched h (D.request E he) (pi t) (pi s) (mul_pos hμ hδ)
  simp only [Lane.request, Batch.part_cons,Batch.part_nil,Batch.v_cons,Batch.v_nil,add_zero] at h₁ h₂
  rcases le_total ((p+q)/2) α with hα | hα
  · refine D.clash E hd ξ N α μ hμ hμ' ?_ h₁
    intro z hz
    change z ≤ p at hz
    exact le_trans (by linarith : μ ≤ -(z-α)) (neg_le_abs _)
  · rw [add_comm (D.r.part ξ N),add_comm (D.r.target.v ξ)] at h₂
    refine E.clash D (fun i j => (hd j i).symm) ξ N α μ hμ hμ' ?_ h₂
    intro z hz
    change q ≤ z at hz
    exact le_trans (by linarith : μ ≤ z-α) (le_abs_self _)

theorem constants (h : S.E.Acts S.F T M) :
    ∃ c : Src → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ t : Vertex Src, ∀ a : Path,
      Tendsto (fun n => ∑ i : K n, w a n i * |M.diag (child t n i) - c t.1|) atTop (𝓝 0) := by
  choose c hc _ ht using fun j => cluster M.diag ‖M.op‖
    (fun p => ⟨M.diag_nn p,M.diag_le p⟩) j (fun s t hs ht => separated h s t (hs.trans ht.symm))
  exact ⟨c,hc,fun t a => ht t.1 t rfl a⟩

end System
end BL.RK
