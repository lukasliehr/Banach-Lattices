import Lean_Code.RK.Tile

/-! # A common cluster value on all weighted rows of one tree -/
open Filter Topology Set
open scoped Classical
noncomputable section
namespace BL.RK

def avg (d : Vertex Src → ℝ) (t : Vertex Src) (a : Path) (S : Set ℝ) (n : ℕ) : ℝ :=
  ∑ i : K n, if d (child t n i) ∈ S then w a n i else 0

private theorem deviation (d : Vertex Src → ℝ) (D : ℝ) (hd : ∀ p, 0 ≤ d p ∧ d p ≤ D)
    (t : Vertex Src) (a : Path) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ D)
    {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∑ i : K n, w a n i * |d (child t n i) - z| ≤
      ε + D * (avg d t a (Iic (z-ε)) n + avg d t a (Ici (z+ε)) n) := by
  refine le_trans ?_ (add_le_add_left (mul_le_of_le_one_left he.le (mass_le a n)) _)
  simp only [avg,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl,hh⟩ := hd (child t n i)
  have ha : |d (child t n i) - z| ≤ D :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := w_nonneg a n i
  have hD := hz.trans hu
  simp only [mem_Iic,mem_Ici]
  split_ifs with h h'
  · linarith
  · rw [add_zero,mul_comm D]
    exact (mul_le_mul_of_nonneg_left ha hb).trans (le_add_of_nonneg_left (by positivity))
  · rw [zero_add,mul_comm D]
    exact (mul_le_mul_of_nonneg_left ha hb).trans (le_add_of_nonneg_left (by positivity))
  · simp only [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hb

theorem cluster (d : Vertex Src → ℝ) (D : ℝ) (hd : ∀ p, 0 ≤ d p ∧ d p ≤ D)
    (c : Src) (hn : ∀ (t u : Vertex Src), t.1 = c → u.1 = c →
      ∀ (a b : Path) (r s : ℝ), r < s →
      Tendsto (avg d t a (Set.Iic r)) atTop (𝓝 0) ∨
      Tendsto (avg d u b (Set.Ici s)) atTop (𝓝 0)) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ D ∧ ∀ t : Vertex Src, t.1 = c → ∀ a : Path,
      Tendsto (fun n => ∑ i : K n, w a n i * |d (child t n i) - z|) atTop (𝓝 0) := by
  let S := {r : ℝ | ∃ t : Vertex Src, t.1 = c ∧ ∃ a : Path,
      ¬Tendsto (avg d t a (Iic r)) atTop (𝓝 0)}
  have hD : D ∈ S := by
    refine ⟨(c,[]),rfl,rootPath,fun h => ?_⟩
    have hh : avg d (c,[]) rootPath (Iic D) = fun _ => 1 := by
      funext n
      simp only [avg,mem_Iic,fun i => (hd i).2, if_true,w_root, Finset.sum_const,
        Finset.card_univ,K,Fintype.card_fin,nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast (P_positive (n+1)).ne')
    rw [hh] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  have hl : 0 ∈ lowerBounds S := by
    rintro r ⟨t,_,a,ha⟩
    by_contra! h
    have hh : avg d t a (Iic r) = fun _ => 0 := by
      funext n
      exact Finset.sum_eq_zero fun i _ => if_neg (not_le_of_gt (h.trans_le (hd _).1))
    exact ha (hh.symm ▸ tendsto_const_nhds)
  let z := sInf S
  have hb : BddBelow S := ⟨0,hl⟩
  have hz : 0 ≤ z := le_csInf ⟨D,hD⟩ (fun _ hr => hl hr)
  have hu : z ≤ D := csInf_le hb hD
  refine ⟨z,hz,hu,fun t ht a => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have h₁ : Tendsto (avg d t a (Iic (z-ε/2))) atTop (𝓝 0) := by
    by_contra h
    exact (sub_lt_self z (half_pos he)).not_ge (csInf_le hb ⟨t,ht,a,h⟩)
  obtain ⟨r,⟨u,hc,b,hb⟩,hr⟩ := exists_lt_of_csInf_lt ⟨D,hD⟩ (lt_add_of_pos_right z (half_pos he))
  have h₂ := (hn u t hc ht b a _ _ hr).resolve_left hb
  have hg := ((h₁.add h₂).const_mul D).const_add (ε/2)
  simp only [mul_zero,add_zero] at hg
  filter_upwards [hg.eventually (gt_mem_nhds (half_lt_self he))] with n hh
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (w_nonneg _ _ _) (abs_nonneg _))]
  exact (deviation d D hd t a hz hu (half_pos he) n).trans_lt hh

end BL.RK
