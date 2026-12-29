import Lean_Code.AB.Basic

/-! # Complete lattice norms on the continuous functions -/

open Filter Topology Set

noncomputable section

namespace BL.AB

theorem supNorm : LatticeNorm (fun f => ‖f‖) := by
  refine ⟨norm_nonneg, norm_add_le, fun a f => ?_, fun _ _ h => HasSolidNorm.solid h,
    fun _ h => norm_eq_zero.mp h⟩
  simp only [norm_smul, Real.norm_eq_abs]

theorem supFatou : Weak True (fun f => ‖f‖) 1 := by
  refine ⟨le_rfl, fun A f hA _ hp hl M hb => ?_⟩
  obtain ⟨a, ha⟩ := hA
  have hf := (hp trivial a ha).trans (hl.1 ha)
  have hc : f ≤ ContinuousMap.const X M := by
    refine hl.2 fun u hu => ContinuousMap.le_def.mpr fun x => ?_
    exact (le_abs_self (u x)).trans (by
      simpa only [Real.norm_eq_abs, ContinuousMap.const_apply] using (u.norm_coe_le_norm x).trans (hb u hu))
  rw [one_mul]
  refine (f.norm_le ((norm_nonneg a).trans (hb a ha))).mpr fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from ContinuousMap.le_def.mp hf x)]
  exact ContinuousMap.le_def.mp hc x

private theorem seriesBound {r : Gauge} (hr : LatticeNorm r) (g : ℕ → E)
    (hg : ∀ i, r (g i) ≤ (1/2 : ℝ)^i) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      r ((∑ k ∈ Finset.range i, g k) - ∑ k ∈ Finset.range j, g k) < ε := by
  let u (i : ℕ) := ∑ k ∈ Finset.range i, g k
  have hb (i j : ℕ) (hij : i ≤ j) :
      r (u j - u i) ≤ 2 * ((1/2 : ℝ)^i - (1/2 : ℝ)^j) := by
    induction j, hij using Nat.le_induction with
    | base => simp [hr.zero]
    | succ j _ ih =>
      have he : u (j+1) - u i = (u j - u i) + g j := by
        simp only [u, Finset.sum_range_succ]
        abel
      rw [he, pow_succ]
      exact (hr.add _ _).trans (by linarith [hg j])
  intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually
      (gt_mem_nhds (half_pos hε))).exists
  have hh (i : ℕ) (hi : N ≤ i) (j : ℕ) (hij : i ≤ j) : r (u j - u i) < ε := by
    refine (hb i j hij).trans_lt ?_
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hi
    have hj : 0 ≤ (1/2 : ℝ)^j := by positivity
    change (1/2 : ℝ)^N < ε / 2 at hN
    linarith
  refine ⟨N, fun i hi j hj => ?_⟩
  rcases le_total j i with h | h
  · exact hh j hj i h
  · rw [← hr.neg_eq, neg_sub]
    exact hh i hi j h

/-- A direct order proof of boundedness of the inverse identity.
A hypothetical sequence of large positive spikes of small total norm
would have a single continuous majorant. -/
theorem complete {r : Gauge} (hr : LatticeNorm r) (hc : Complete r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, ‖f‖ ≤ C * r f := by
  by_contra! h
  have aux (i : ℕ) : ∃ f : E, 0 ≤ f ∧ ‖f‖ = (i:ℝ) + 1 ∧ r f ≤ (1/2 : ℝ)^i := by
    let a : ℝ := i + 1
    let d := (1/2 : ℝ)^i
    have ha : 0 < a := by unfold a; positivity
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨g, hg⟩ := h (a / d) (div_pos ha hd)
    have hng : 0 < ‖g‖ := (mul_nonneg (div_pos ha hd).le (hr.nonneg g)).trans_lt hg
    refine ⟨(a / ‖g‖) • |g|, smul_nonneg (div_pos ha hng).le (abs_nonneg _), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hng), norm_abs_eq_norm,
        div_mul_cancel₀ _ hng.ne']
    · rw [hr.smul, hr.abs_eq, abs_of_pos (div_pos ha hng), div_mul_eq_mul_div]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at hg
      exact (div_le_iff₀ hng).mpr (by change a * r g ≤ d * ‖g‖; linarith)
  choose g hg hn hb using aux
  obtain ⟨s, hs⟩ := hc _ (seriesBound hr g hb)
  obtain ⟨i, hi⟩ := exists_nat_gt ‖s‖
  have hp : r ((g i - s)⁺) ≤ 0 := by
    apply ge_of_tendsto hs
    filter_upwards [eventually_gt_atTop i] with k hk
    have hle : g i ≤ ∑ j ∈ Finset.range k, g j :=
      Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_range.mpr hk)
    refine hr.solid ?_
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact sup_le ((sub_le_sub_right hle s).trans (le_abs_self _)) (abs_nonneg _)
  have he := hr.eq_zero (le_antisymm hp (hr.nonneg _))
  have hgs : g i ≤ s := sub_nonpos.mp ((le_posPart _).trans he.le)
  have hle := supNorm.mono (hg i) hgs
  rw [hn] at hle
  linarith

end BL.AB
