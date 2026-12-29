import Lean_Code.RK.Raw

/-! # Concentrating large rows at finitely many base vertices -/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK.Y

variable {C : Type} {x y : Y C}

def Tight (x : Y C) : Prop :=
  ∀ ε > 0, ∃ S : Set (Vertex C), S.Finite ∧
    ∀ t ∉ S, |x t| < ε ∧ ∀ n, rowSum x t n < ε

namespace Tight

theorem of_raw (h : x ∈ raw C) : Tight x := by
  intro ε he
  obtain ⟨S,hS,e⟩ := (mem_raw_iff x).mp h _ he
  obtain ⟨T,hT,f⟩ := raw_rows h he
  refine ⟨S ∪ (Prod.fst '' T),hS.union (hT.image _),fun t ht => ⟨?_,fun n => ?_⟩⟩
  · have hh := (mask Sᶜ x).apply_le t
    rw [mask_of_mem (show t ∈ Sᶜ from fun h' => ht (.inl h'))] at hh
    exact hh.trans_lt e
  · exact f _ _ fun h' => ht (.inr ⟨_,h',rfl⟩)

theorem add (h : Tight x) (k : Tight y) : Tight (x+y) := by
  intro ε he
  obtain ⟨S,hS,e⟩ := h _ (half_pos he)
  obtain ⟨T,hT,f⟩ := k _ (half_pos he)
  refine ⟨S ∪ T,hS.union hT,fun p hp => ?_⟩
  obtain ⟨a,b⟩ := e p fun h' => hp (.inl h')
  obtain ⟨c,d⟩ := f p fun h' => hp (.inr h')
  rw [← add_halves ε]
  exact ⟨(abs_add_le ..).trans_lt (add_lt_add a c),
    fun n => (rowSum_add ..).trans_lt (add_lt_add (b n) (d n))⟩

theorem smul (h : Tight x) (r : ℝ) : Tight (r • x) := by
  intro ε he
  by_cases hr : r = 0
  · exact ⟨∅,finite_empty,fun p _ => by simp [hr,rowSum,he]⟩
  have ha := abs_pos.mpr hr
  obtain ⟨S,hS,e⟩ := h _ (div_pos he ha)
  refine ⟨S,hS,fun p hp => ?_⟩
  obtain ⟨a,b⟩ := e p hp
  constructor
  · simpa [abs_mul,mul_comm] using (lt_div_iff₀ ha).mp a
  · intro n
    simpa [rowSum,abs_mul,Finset.sum_mul,Finset.mul_sum,mul_comm] using (lt_div_iff₀ ha).mp (b n)

theorem close (h : ∀ ε > 0, ∃ y : Y C, Tight y ∧ ‖x - y‖ < ε) : Tight x := by
  intro ε he
  obtain ⟨y,hy,d⟩ := h _ (half_pos he)
  obtain ⟨S,hS,e⟩ := hy _ (half_pos he)
  refine ⟨S,hS,fun p hp => ?_⟩
  obtain ⟨a,b⟩ := e p hp
  rw [← sub_add_cancel x y,← add_halves ε]
  exact ⟨(abs_add_le ..).trans_lt
    (add_lt_add (((x-y).apply_le p).trans_lt d) a),
    fun n => (rowSum_add ..).trans_lt (add_lt_add (((x-y).row_le p n).trans_lt d) (b n))⟩

theorem closed : IsClosed {x : Y C | Tight x} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply close
  intro ε he
  simpa only [dist_eq_norm,Set.mem_ofPred_eq] using Metric.mem_closure_iff.mp hx ε he

theorem shift_tight (h : Tight x) : Tight (shift x) := by
  intro ε he
  obtain ⟨S,hS,e⟩ := h _ he
  have ht := (scale_null.mul_const ‖x‖).eventually (gt_mem_nhds
    (show (0:ℝ) * ‖x‖ < ε by simpa using he))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  let T := ⋃ t ∈ S, rows t (Set.Iio N)
  have hT : T.Finite := hS.biUnion fun t _ => finite_rows _ (Set.finite_Iio _)
  have hm (p : Vertex C) (hp : p ∉ S) : ∀ n, rowSum (shift x) p n < ε := by
    intro n
    rw [shift_row]
    linarith [(e p hp).1,abs_nonneg (x p)]
  refine ⟨S ∪ T,hS.union hT,fun p hp => ⟨?_,hm p (fun h => hp (.inl h))⟩⟩
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩
  · simpa using he
  by_cases ht : t ∈ S
  · have hle : N ≤ n := le_of_not_gt fun h' =>
      hp (.inr (mem_iUnion₂.mpr ⟨t,ht,child_rows.mpr ⟨rfl,h'⟩⟩))
    rw [shift_child,abs_mul,abs_of_pos (scale_pos _)]
    exact (mul_le_mul_of_nonneg_left (x.apply_le _) (scale_pos _).le).trans_lt (hN n hle)
  · exact (child_le_row ..).trans_lt (hm _ ht n)

theorem lift_tight (h : Tight x) : Tight (lift x) := by
  have ha (n : ℕ) : ∃ y : Y C, Tight y ∧
      ‖lift x - y‖ ≤ (1/4:ℝ)^n * ‖lift x‖ := by
    induction n with
    | zero => exact ⟨0,of_raw (Submodule.zero_mem _),by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := ih
      refine ⟨x + shift y,h.add hy.shift_tight,?_⟩
      have hh : lift x - (x + shift y) = shift (lift x - y) := by
        rw [map_sub]
        conv => lhs; lhs; rw [lift_eq]
        abel
      rw [hh,pow_succ',mul_assoc]
      exact (shift_norm _).trans (mul_le_mul_of_nonneg_left e (by norm_num))
  apply close
  intro ε he
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const ‖lift x‖)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  obtain ⟨y,hy,hy'⟩ := ha n
  exact ⟨y,hy,hy'.trans_lt hn⟩

theorem of_U (h : x ∈ U C) : Tight x := by
  simpa using (of_raw (mem_U.mp h)).lift_tight

end Tight
end BL.RK.Y
