import Lean_Code.Dyadic.Reflexive.Defs

/-!
# Norm density of truncations in the dual

A large positive part gives a positive unit-ball witness for the original
linear form by the dual interval formula. For f - nφ such witnesses have
φ-values tending to zero.
-/

open Filter Topology Set
open scoped BL
noncomputable section

namespace BL.Q8
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

private theorem positive_witness (f : Dual X) :
    ∃ y : X, 0 ≤ y ∧ ‖y‖ ≤ 1 ∧ ‖f⁺‖ ≤ 4 * f y := by
  obtain ⟨x, hx, hx', he⟩ := dual_almost_norming f⁺
  have hb := he (posPart_nonneg f)
  rcases (dual_nonneg_iff.mp (posPart_nonneg f) x hx).eq_or_lt with hz | hp
  · rw [← hz, mul_zero] at hb
    exact ⟨0, le_rfl, by simp, by simpa only [map_zero, mul_zero]⟩
  have hn : (f '' Icc 0 x).Nonempty := ⟨f 0, 0, ⟨le_rfl, hx⟩, rfl⟩
  have hlt : f⁺ x / 2 < sSup (f '' Icc 0 x) := by
    rw [← dual_posPart_apply _ hx]
    exact half_lt_self hp
  obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup hn hlt
  have hnorm := norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg hy.1).le.trans (hy.2.trans (le_abs_self x)))
  exact ⟨y, hy.1, hnorm.trans hx', by linarith⟩

/-- The order truncations of a functional at nφ converge in operator norm. -/
theorem NullTest.truncations {φ : Dual X} (h : NullTest φ) (hφ : 0 ≤ φ) (f : Dual X) :
    Tendsto (fun n : ℕ => f ⊓ n • φ) atTop (𝓝 f) := by
  choose x hp hb he using fun n : ℕ => positive_witness (f - n • φ)
  have he' (n : ℕ) : ‖(f - n • φ)⁺‖ ≤ 4 * (f (x n) - n * φ (x n)) := by
    simpa only [sub_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_apply, smul_eq_mul] using he n
  have hpφ (n : ℕ) := dual_nonneg_iff.mp hφ (x n) (hp n)
  have hle (n : ℕ) : (n : ℝ) * φ (x n) ≤ f (x n) := by
    linarith only [he' n, norm_nonneg ((f - n • φ)⁺)]
  have hlim : Tendsto (fun n => φ (x n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (‖f‖ / ε)
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpφ _)]
    have hb' : (n : ℝ) * φ (x n) ≤ ‖f‖ := by
      exact (hle n).trans ((Real.le_norm_self _).trans
        ((f.le_opNorm_of_le (hb n)).trans_eq (mul_one _)))
    have hh := (div_lt_iff₀ hε).mp (hm.trans_le (Nat.cast_le.mpr hn))
    exact lt_of_not_ge fun hge => hh.not_ge
      ((mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)).trans hb')
  have hf := h x hp ⟨1, hb⟩ hlim f
  have hzero : Tendsto (fun n : ℕ => (f - n • φ)⁺) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => 4 * f (x n)) ?_ ?_
    · intro n
      exact (he' n).trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hpφ n))) (by norm_num))
    · simpa only [mul_zero] using hf.const_mul 4
  simpa only [inf_eq_sub_posPart_sub, sub_zero] using
    (tendsto_const_nhds (x := f)).sub hzero

/-- A positive bidual vector vanishing on φ vanishes on all functionals. -/
theorem NullTest.eq_zero {φ : Dual X} (h : NullTest φ) (hφ : 0 ≤ φ)
    {ξ : Bidual X} (hξ : 0 ≤ ξ) (hz : ξ φ = 0) : ξ = 0 := by
  apply dual_ext
  intro f hf
  have he (n : ℕ) : ξ (f ⊓ n • φ) = 0 := by
    have hu := dual_mono_iff.mpr hξ (show f ⊓ n • φ ≤ n • φ from inf_le_right)
    rw [map_nsmul, hz, smul_zero] at hu
    exact le_antisymm hu (dual_nonneg_iff.mp hξ _ (le_inf hf (nsmul_nonneg hφ n)))
  have ht := (ξ.continuous.tendsto f).comp (h.truncations hφ f)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

end BL.Q8
