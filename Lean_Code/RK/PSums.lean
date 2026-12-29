import Lean_Code.RK.Bridge

/-! # Norm convergence of the column series

For a positive matrix, truncate by arbitrary finite sets of vertices.
The inputs with vanishing remainder form a closed subspace. Lifted
tails have the same limits as ordinary tails on the thin strips.
-/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace BL.RK

open Y

namespace Mat

variable (K : Mat Src Tgt)

def summing : Submodule ℝ (Y Src) where
  carrier := {x | Tendsto (fun s : Finset (Vertex Src) =>
    K.op (mask (s : Set (Vertex Src))ᶜ x)) atTop (𝓝 0)}
  zero_mem' := by
    have hh (S : Set (Vertex Src)) : mask S (0 : Y Src) = 0 := Y.ext fun t => by simp [mask_apply]
    simp [hh]
  add_mem' := by
    intro x y hx hy
    simpa only [mem_ofPred,mask_add,map_add,add_zero] using
      (show Tendsto (fun s : Finset (Vertex Src) =>
        K.op (mask (s : Set (Vertex Src))ᶜ x)) atTop (𝓝 0) from hx).add hy
  smul_mem' := by
    intro r x hx
    simpa only [mem_ofPred,mask_smul,map_smul,smul_zero] using
      (show Tendsto (fun s : Finset (Vertex Src) =>
        K.op (mask (s : Set (Vertex Src))ᶜ x)) atTop (𝓝 0) from hx).const_smul r

theorem mem_summing (x : Y Src) : x ∈ K.summing ↔
    ∀ ε > 0, ∀ᶠ s : Finset (Vertex Src) in atTop, ‖K.op (mask (s : Set (Vertex Src))ᶜ x)‖ < ε := by
  change Tendsto _ _ _ ↔ _
  simp only [Metric.tendsto_nhds,dist_zero_right]

theorem summing_closed : IsClosed (K.summing : Set (Y Src)) := by
  apply isClosed_of_closure_subset
  intro x hx
  refine (K.mem_summing x).mpr fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt (half_pos he) ‖K.op‖
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx δ hd
  rw [dist_eq_norm] at hxy
  filter_upwards [(K.mem_summing y).mp hy _ (half_pos he)] with s hs
  let S := (s : Set (Vertex Src))ᶜ
  have hh : ‖K.op (mask S (x-y))‖ < ε/2 :=
    (K.op.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left
      ((mask_norm S _).trans hxy.le) (norm_nonneg _)).trans_lt hδ)
  rw [mask_sub,map_sub] at hh
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add hh hs).trans_eq (add_halves ε))

theorem summing_approx {x : Y Src} (y : ℕ → Y Src)
    (hy : ∀ n, 0 ≤ y n) (h : ∀ n, x - y n ∈ K.summing)
    (ht : Tendsto (fun n => K.op (y n)) atTop (𝓝 0)) : x ∈ K.summing := by
  refine (K.mem_summing x).mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht _ (half_pos he)).exists
  rw [dist_zero_right] at hn
  filter_upwards [(K.mem_summing _).mp (h n) _ (half_pos he)] with s hs
  let S := (s : Set (Vertex Src))ᶜ
  have hh : ‖K.op (mask S (y n))‖ < ε/2 :=
    (Op.solid (K.pos (mask_nonneg S (hy n))) (K.mono (mask_le S (hy n)))).trans_lt hn
  rw [mask_sub,map_sub] at hs
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add hs hh).trans_eq (add_halves ε))

theorem summing_raw {x : Y Src} (hx : x ∈ raw Src) : x ∈ K.summing := by
  have hh := (K.op.continuous.tendsto x).comp (mask_tendsto hx)
  have he (s : Finset (Vertex Src)) :
      K.op (mask (s : Set (Vertex Src))ᶜ x) = K.op x - K.op (mask s x) := by
    rw [eq_sub_iff_add_eq',← map_add,mask_add_compl]
  change Tendsto _ _ _
  simpa only [Function.comp_def,he,sub_self] using hh.const_sub (K.op x)


theorem lift_null {t : Vertex Src} {a : Path} {x : Y Src} (hx : Strip t a x)
    (ht : Tendsto (fun n => K.op (tail t n x)) atTop (𝓝 0)) :
    Tendsto (fun n => K.op (lift (tail t n x))) atTop (𝓝 0) := by
  have hh := ((K.op.continuous.tendsto 0).comp hx.lift_error).add ht
  simpa only [Function.comp_def,map_sub,map_zero,sub_add_cancel,zero_add] using hh

theorem shiftPow_bound {x : Y Src} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (shift ^ m) x ∧ (shift ^ m) x ≤ lift x := by
  induction m with
  | zero => rw [pow_zero]; exact ⟨hx,le_lift hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨shift_pos ih.1,?_⟩
    have hh := shift_pos (sub_nonneg.mpr ih.2)
    rw [map_sub,sub_nonneg] at hh
    exact hh.trans (by rw [shift_lift, lift_shift]; exact sub_le_self _ hx)

def RootNull := ∀ p : Vertex Src, Tendsto
    (fun n => K.op (tail p n (shift (atom p)))) atTop (𝓝 0)

theorem summing_shift (hroot : K.RootNull) (m : ℕ) {x : Y Src} (hx : x ∈ raw Src) :
    (shift ^ m) x ∈ K.summing := by
  induction m generalizing x with
  | zero => rw [pow_zero]; exact K.summing_raw hx
  | succ m ih =>
    have hatom (p : Vertex Src) : (shift ^ (m+1)) (atom p) ∈ K.summing := by
      rw [pow_succ]
      let y n := tail p n (shift (atom p))
      have hu (n) := shiftPow_bound (tail_pos p n (shift_pos (atom_nonneg p))) m
      have hh := K.lift_null (Strip.initial p) (hroot p)
      apply K.summing_approx (fun n => (shift ^ m) (y n)) (fun n => (hu n).1)
      · intro n
        change (shift ^ m) (shift (atom p)) - (shift ^ m) (tail p n (shift (atom p))) ∈ _
        rw [← map_sub,tail,sub_sub_cancel]
        exact ih (cut_raw _ _ _)
      · apply Metric.tendsto_nhds.mpr
        intro ε he
        filter_upwards [Metric.tendsto_nhds.mp hh ε he] with n hn
        rw [dist_zero_right] at hn ⊢
        exact (Op.solid (K.pos (hu n).1) (K.mono (hu n).2)).trans_lt hn
    refine closure_minimal (s := (fd Src : Set (Y Src)))
      (t := (shift ^ (m+1)) ⁻¹' (K.summing : Set (Y Src))) ?_
      (K.summing_closed.preimage (shift ^ (m+1)).continuous) hx
    intro z hz
    obtain ⟨s,e⟩ := mem_fd_sum hz
    change (shift ^ (m+1)) z ∈ K.summing
    rw [e,map_sum]
    exact K.summing.sum_mem fun i _ => by rw [map_smul]; exact K.summing.smul_mem _ (hatom i)


theorem summing_U (hroot : K.RootNull) {x : Y Src} (hx : x ∈ U Src) : x ∈ K.summing := by
  have he (n : ℕ) : x - (shift ^ n) x ∈ K.summing := by
    induction n with
    | zero => rw [pow_zero]; exact (sub_self x).symm ▸ K.summing.zero_mem
    | succ n ih =>
      have hh := K.summing.add_mem ih (K.summing_shift hroot n (mem_U.mp hx))
      rw [delta_eq,map_sub,sub_add_sub_cancel] at hh
      rw [pow_succ]
      exact hh
  have hb (n : ℕ) : ‖(shift ^ n) x‖ ≤ (1/4:ℝ)^n * ‖x‖ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      exact (shift_norm _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const ‖x‖
  rw [zero_mul] at ht
  have hz : Tendsto (fun n : ℕ => (shift ^ n) x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb ht)
  exact K.summing_closed.mem_of_tendsto
    (show Tendsto (fun n : ℕ => x - (shift ^ n) x) atTop (𝓝 x) from by
      simpa only [sub_zero] using hz.const_sub x) (Eventually.of_forall he)

theorem summing_strip (hroot : K.RootNull) {t : Vertex Src} {a : Path} {x : Y Src}
    (hx : Strip t a x) (ht : Tendsto (fun n => K.op (tail t n x)) atTop (𝓝 0)) :
    lift x ∈ K.summing := by
  apply K.summing_approx (fun n => lift (tail t n x))
    (fun n => lift_pos (tail_pos _ _ hx.pos)) _ (K.lift_null hx ht)
  intro n
  rw [← map_sub,tail,sub_sub_cancel]
  exact K.summing_U hroot (lift_mem_U (cut_raw _ _ _))

theorem summing_series {x : Y Src} (hx : x ∈ K.summing) :
    HasSum (fun p => x p • K.op (atom p)) (K.op x) := by
  have ht : Tendsto (fun s : Finset (Vertex Src) =>
      K.op (mask (s : Set (Vertex Src))ᶜ x)) atTop (𝓝 0) := hx
  have hh := ht.const_sub (K.op x)
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun s => ?_)
  rw [← map_sub,sub_eq_iff_eq_add.mpr (mask_add_compl _ _).symm,mask_finset,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

end Mat
end BL.RK
