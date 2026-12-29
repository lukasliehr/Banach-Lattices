import Lean_Code.RK.Center

/-! # The mixed request and the relation between the tree constants -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section

namespace BL.RK

open Y

namespace Mixed

variable {C : Type}

def ones : Scores := fun _ _ => 1

def slot (c : C) : Slot C :=
  ⟨(c,[]),rootPath,singletonWin id,oneUse_single strictMono_id,ones,allBits⟩

def path (b : Bits) := spawn rootPath (chosen (singletonWin id) b) ones b

theorem mass (b : Bits) {n : ℕ} (hn : n ∈ Q5.Select.path b) :
    (∑ i : K n, w (path b) n i) = 1 := by
  apply le_antisymm (mass_le _ _)
  have he := score rootPath (chosen (singletonWin id) b) ones b n
    ⟨n,hn,Finset.mem_singleton_self _⟩ (Nat.zero_le _)
  have hh : (∑ i : K n, w rootPath n i) = 1 := by
    simp [w_root,mul_inv_cancel₀ (realP_pos (n+1)).ne']
  simpa only [ones,mul_one,hh,path] using he

theorem value (c : C) (b : Bits) (n) (i : K n) :
    (slot c).v b (child (c,[]) n i) = w (path b) n i :=
  full_here _ _ _ _

theorem off (c d : C) (h : d ≠ c) (b : Bits) (n) (i : K n) :
    (slot c).v b (child (d,[]) n i) = 0 :=
  ((slot c).strip b).on.off (fun he => h (congrArg Prod.fst he)) n i

theorem not_raw (c : C) (b : Bits) : (slot c).v b ∉ raw C := by
  intro h
  have ht := (raw_row_null h (c,[])).comp (sample_inc b).tendsto_atTop
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  apply hn.not_ge
  change 1 ≤ rowSum ((slot c).v b) (c,[]) (sampleIndices b n)
  rw [← mass b (sample_mem b n)]
  exact sum_le_sum fun i _ => (value c b _ i).ge.trans (le_abs_self _)

def src : Batch Src := [slot 0,slot 1,slot 2]
def dst : Batch Tgt := [slot 0,slot 1]

theorem copy_slot (j : Fin 2) (c : Src) (b : Bits) :
    proj j ((slot c).v b) =
      if c = 0 ∨ c = j.succ then (slot (nameTo c)).v b else 0 :=
  (slot c).proj_v j b

theorem copy (j : Fin 2) (b : Bits) : proj j (src.v b) = dst.v b := by
  fin_cases j <;> simp +decide [src,dst,copy_slot,nameTo]

def request : Request where
  src := src
  dst := dst
  M := ⟨proj 0,fun {_} => proj_pos 0,proj_normal 0⟩
  probe := trivialProbe
  ne b := by
    intro h
    apply not_raw (0:Tgt) b
    apply raw_between h ((slot (0:Tgt)).pos _)
    simp only [dst,Batch.v_cons,Batch.v_nil,add_zero]
    exact le_add_of_nonneg_right ((slot _).pos _)
  copy j b := Or.inl (copy j b)
  hit b := ⟨0,copy 0 b⟩

theorem target_value (d : Tgt) (b : Bits) (n) (i : K n) :
    dst.v b (child (d,[]) n i) = w (path b) n i := by
  simp only [dst,Batch.v_cons,Batch.v_nil,add_zero,Y.add_apply]
  have hd : d = 0 ∨ d = 1 := by fin_cases d <;> decide
  rcases hd with rfl|rfl
  · rw [value,off (1:Tgt) 0 (by decide),add_zero]
  · rw [off (0:Tgt) 1 (by decide),value,zero_add]

theorem diag_slot (M : Mat Src Tgt) (c : Src) (d : Tgt) (b : Bits)
    {n N : ℕ} (hn : N ≤ n) (i : K n) :
    M.diagOp ((slot c).part b N) (child (d,[]) n i) =
      if nameTo c = d then M.diag (child (c,[]) n i) * w (path b) n i else 0 := by
  have hh : OnRows (c,[]) ((slot c).part b N) := (slot c).part_on _ _
  split
  · next he =>
    subst d
    change M.diagOp _ (child (pi (c,[])) n i) = _
    rw [M.diag_child hh]
    change M.diag _ * tail (c,[]) N ((slot c).v b) (child (c,[]) n i) = _
    rw [tail_child,if_pos hn,value]
  · next he => exact (M.diag_rows hh).off (s := (d,[])) (fun e => he (congrArg Prod.fst e).symm) _ _

def vector (M : Mat Src Tgt) (b : Bits) (N : ℕ) := M.diagOp (src.part b N)

theorem vecA (M : Mat Src Tgt) (b : Bits) {n N : ℕ} (hn : N ≤ n) (i : K n) :
    vector M b N (child (0,[]) n i) = M.diag (child (0,[]) n i) * w (path b) n i := by
  simp only [vector,src,Batch.part_cons,Batch.part_nil,add_zero,map_add,Y.add_apply,diag_slot M _ _ b hn]
  simp +decide

theorem vecB (M : Mat Src Tgt) (b : Bits) {n N : ℕ} (hn : N ≤ n) (i : K n) :
    vector M b N (child (1,[]) n i) =
      (M.diag (child (1,[]) n i) + M.diag (child (2,[]) n i)) * w (path b) n i := by
  simp only [vector,src,Batch.part_cons,Batch.part_nil,add_zero,map_add,Y.add_apply,diag_slot M _ _ b hn]
  simp +decide [add_mul]

private theorem clip_bound (r α d W : ℝ) (hw : 0 ≤ W) :
    W * min 1 |r-α| ≤ |min |d*W - α*W| W| + W * |d-r| := by
  refine le_trans ?_ (add_le_add (le_abs_self _) le_rfl)
  rw [← sub_mul,abs_mul,abs_of_nonneg hw,add_comm]
  apply sub_le_iff_le_add'.mp
  apply le_min
  · have hh : |r-α| ≤ |d-α| + |d-r| := by
      rw [show r-α = (d-α) - (d-r) by ring]
      exact abs_sub _ _
    rw [← mul_sub,mul_comm |d-α|]
    exact mul_le_mul_of_nonneg_left (by linarith [min_le_right (1:ℝ) |r-α|]) hw
  · exact (sub_le_self _ (mul_nonneg hw (abs_nonneg _))).trans
      (mul_le_of_le_one_right hw (min_le_left _ _))

theorem cost (M : Mat Src Tgt) (b : Bits) (N : ℕ) {n : ℕ} (hn : n ∈ Q5.Select.path b)
    (d : Tgt) (f : K n → ℝ)
    (hf : ∀ i, vector M b N (child (d,[]) n i) = f i * w (path b) n i)
    (α r : ℝ) :
    min 1 |r-α| ≤ rowSum (mismatch (vector M b N) (dst.v b) α) (d,[]) n +
      ∑ i : K n, w (path b) n i * |f i - r| := by
  calc min 1 |r-α|
    _ = ∑ i : K n, w (path b) n i * min 1 |r-α| := by rw [← sum_mul,mass b hn,one_mul]
    _ ≤ _ := by
      rw [rowSum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [mismatch,Y.inf_apply,Y.abs_apply,Y.sub_apply,Y.smul_apply,hf,target_value]
      exact clip_bound _ _ _ _ (w_nonneg _ _ _)

theorem costA (M : Mat Src Tgt) (c : Src → ℝ) (b : Bits) {n N : ℕ}
    (hn : n ∈ Q5.Select.path b) (hN : N ≤ n) (α : ℝ) :
    min 1 |c 0-α| ≤ rowSum (mismatch (vector M b N) (dst.v b) α) (0,[]) n +
      deviation M c (0,[]) (path b) n :=
  cost M b N hn 0 _ (vecA M b hN) α (c 0)

theorem costB (M : Mat Src Tgt) (c : Src → ℝ) (b : Bits) {n N : ℕ}
    (hn : n ∈ Q5.Select.path b) (hN : N ≤ n) (α : ℝ) :
    min 1 |c 1+c 2-α| ≤ rowSum (mismatch (vector M b N) (dst.v b) α) (1,[]) n +
      (deviation M c (1,[]) (path b) n + deviation M c (2,[]) (path b) n) := by
  refine (cost M b N hn 1 _ (vecB M b hN) α (c 1+c 2)).trans (add_le_add le_rfl ?_)
  rw [deviation,deviation,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add, add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (w_nonneg _ _ _)

end Mixed

namespace System

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}
variable {c : Src → ℝ}

theorem relation (h : S.E.Acts S.F T M) (hc : Centers M c) :
    c 0 = c 1 + c 2 := by
  by_contra hn
  let ε := min 1 |c 0 - (c 1 + c 2)| / 8
  have he : 0 < ε := div_pos (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr hn)))
    (by norm_num)
  obtain ⟨b,N,α,ha,hb⟩ := matched h Mixed.request (0,[]) (1,[]) he
  have hsmall (i : Src) : ∀ᶠ n in atTop, deviation M c (i,[]) (Mixed.path b) n < ε :=
    (hc (i,[]) (Mixed.path b)).eventually (gt_mem_nhds he)
  have ht := (sample_inc b).tendsto_atTop
  obtain ⟨k,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,hle⟩ :=
    (ht.eventually (((((ha.and hb).and (hsmall 0)).and (hsmall 1)).and (hsmall 2)).and
      (eventually_ge_atTop N))).exists
  let n := sampleIndices b k
  have hn' : n ∈ Q5.Select.path b := sample_mem b _
  have hx : min 1 |c 0-α| < ε + ε :=
    (Mixed.costA M c b hn' hle α).trans_lt (add_lt_add h₁ h₃)
  have hy : min 1 |c 1+c 2-α| < ε + (ε + ε) :=
    (Mixed.costB M c b hn' hle α).trans_lt (add_lt_add h₂ (add_lt_add h₄ h₅))
  have hs : ε ≤ 1/8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  rw [min_lt_iff] at hx hy
  have hx' := hx.resolve_left (by linarith)
  have hy' := hy.resolve_left (by linarith)
  have ha' := abs_sub_le (c 0) α (c 1+c 2)
  rw [abs_sub_comm α] at ha'
  have hu : ε ≤ |c 0 - (c 1+c 2)|/8 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  linarith

end System
end BL.RK
