import Lean_Code.Free.PConvex
import Lean_Code.Free.Universal.Extension

/-! # The two endpoint convexity conditions -/

open scoped ENNReal
namespace BL.F1
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [HasSolidNorm X] in
private theorem modulus_smul_unit {r : ℝ} (h : |r| ≤ 1) (x : X) : |r • x| ≤ |x| := by
  rcases le_total 0 r with hr | hr
  · rw [← smul_modulus hr]
    exact smul_le_of_le_one_left (abs_nonneg _) ((le_abs_self _).trans h)
  · rw [← abs_neg (r • x), ← neg_smul, ← smul_modulus (neg_nonneg.mpr hr)]
    exact smul_le_of_le_one_left (abs_nonneg _) ((neg_le_abs _).trans h)

/-- Every real normed vector lattice with a solid norm is 1-convex. -/
theorem pConvex_one : PConvex 1 X := by
  intro n k hk v a h
  have hc (j : Fin k) (i : Fin n) : |a j i| ≤ 1 := by
    have hu := h j (Pi.single i 1)
    rw [dotProduct_single_one] at hu
    change |a j i| ≤ ‖PiLp.single (β := fun _ : Fin n => ℝ) 1 i (1 : ℝ)‖ at hu
    simpa only [PiLp.norm_single, norm_one] using hu
  let f (j : Fin k) := |∑ i, a j i • v i|
  have hn : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  have hlo : 0 ≤ Finset.univ.sup' hn f :=
    (abs_nonneg _).trans (Finset.le_sup' f hn.choose_spec)
  have hhi : Finset.univ.sup' hn f ≤ ∑ i, |v i| := by
    apply Finset.sup'_le
    intro j _
    exact (BL.abs_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => modulus_smul_unit (hc j i) (v i))
  refine (norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg hlo).le.trans (hhi.trans (le_abs_self _)))).trans ?_
  rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simpa only [norm_abs_eq_norm, ENNReal.toReal_one, div_one, Real.rpow_one,
    WithLp.ofLp_toLp, norm_norm] using norm_sum_le Finset.univ (fun i => |v i|)

omit [PosSMulMono ℝ X] in
private theorem am_of_top (h : PConvex ∞ X) : BL.IsAMSpace X := by
  intro x y hx hy
  let v : Fin 2 → X := ![x, y]
  let a : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
  have ha (j : Fin 2) (t : Fin 2 → ℝ) : |a j ⬝ᵥ t| ≤ ‖WithLp.toLp ∞ t‖ := by
    rw [show a j = Pi.single j 1 from rfl, single_dotProduct, one_mul, PiLp.norm_toLp]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm t j
  have htest := h 2 2 (by decide) v a ha
  have hf (j : Fin 2) : ∑ i, a j i • v i = v j := by
    simp [a, Pi.single_apply, ite_smul]
  simp_rw [hf] at htest
  let z := Finset.univ.sup' (show (Finset.univ : Finset (Fin 2)).Nonempty by simp)
    (fun j => |v j|)
  have hle (j : Fin 2) : v j ≤ z :=
    (le_abs_self _).trans (Finset.le_sup' (fun i => |v i|) (Finset.mem_univ j))
  apply le_antisymm
  · have hm : x ⊔ y ≤ z := sup_le (hle 0) (hle 1)
    have hpos : 0 ≤ x ⊔ y := hx.trans le_sup_left
    refine (norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg hpos).le.trans (hm.trans (le_abs_self _)))).trans (htest.trans ?_)
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (le_max_left _ _))]
    intro i
    fin_cases i <;> simp [v]
  · apply max_le
    · exact norm_le_norm_of_abs_le_abs
        ((abs_of_nonneg hx).le.trans (le_sup_left.trans (le_abs_self _)))
    · exact norm_le_norm_of_abs_le_abs
        ((abs_of_nonneg hy).le.trans (le_sup_right.trans (le_abs_self _)))

omit [PosSMulMono ℝ X] in
private theorem top_of_am (ham : BL.IsAMSpace X) : PConvex ∞ X := by
  intro n k hk v a h
  let M := ‖WithLp.toLp ∞ (fun i => ‖v i‖)‖
  have hlin (j : Fin k) : ‖∑ i, a j i • v i‖ ≤ M := by
    let t : Fin n → ℝ := fun i => if 0 ≤ a j i then ‖v i‖ else -‖v i‖
    have he : ∑ i, ‖a j i • v i‖ = a j ⬝ᵥ t := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hi : 0 ≤ a j i
      · simp [t, hi, abs_of_nonneg hi]
      · simp [t, hi, abs_of_neg (not_le.mp hi)]
    refine (norm_sum_le _ _).trans (he.le.trans ((le_abs_self _).trans ((h j t).trans ?_)))
    apply scalar_mono ∞
    intro i
    unfold t
    split <;> simp
  have hn : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  refine (Finset.sup'_induction hn (fun j => |∑ i, a j i • v i|)
    (p := fun z => 0 ≤ z ∧ ‖z‖ ≤ M) ?_ ?_).2
  · intro x hx y hy
    exact ⟨hx.1.trans le_sup_left, (ham x y hx.1 hy.1).le.trans (max_le hx.2 hy.2)⟩
  · intro j _
    exact ⟨abs_nonneg _, (norm_abs_eq_norm _).le.trans (hlin j)⟩

omit [PosSMulMono ℝ X] in
/-- Constant-one convexity at infinity is exactly the AM identity. -/
theorem pConvex_top_iff : PConvex ∞ X ↔ BL.IsAMSpace X :=
  ⟨am_of_top, top_of_am⟩

end BL.F1
