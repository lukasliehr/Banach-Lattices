import Lean_Code.Dyadic.Images.Lower
import Lean_Code.Dyadic.Transfer

/-! # Small images under arbitrary operators into a Banach lattice -/

open Filter Topology Finset
noncomputable section
namespace BL.Q8

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem Tracks.operator_bound {x : ℕ → X} {v : ℕ → Vec} (h : Tracks x v)
    (T : X →L[ℝ] Y) (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
    ‖∑ i ∈ s, (e i * Real.sqrt (c i)) • T (x i)‖ ≤
      ‖T‖ * (2 * Real.sqrt (gauge (∑ i ∈ s, c i • v i))) := by
  let a := fun i => e i * Real.sqrt (c i)
  have heq : ∑ i ∈ s, (e i * Real.sqrt (c i)) • T (x i) =
      T (∑ i ∈ s, a i • x i) := by simp only [map_sum,map_smul,a]
  rw [heq]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (gauge_nonneg _),show (2:ℝ)^2=4 by norm_num]
  refine (h.le s a).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine gauge_mono (sum_nonneg (fun i _ => smul_nonneg (sq_nonneg _) (h.positive i)))
    (sum_le_sum ?_)
  intro i _
  apply smul_le_smul_of_nonneg_right _ (h.positive i)
  unfold a
  rw [mul_pow,Real.sq_sqrt (hc i),← sq_abs]
  exact mul_le_of_le_one_left (hc i) ((pow_le_pow_left₀ (abs_nonneg _) (he i) 2).trans_eq
    (one_pow _))

private theorem no_persistent_image {x : ℕ → X} {v : ℕ → Vec} (h : Tracks x v)
    (T : X →L[ℝ] Y) (φ : StrongDual ℝ Y) (hφ : Monotone φ) {ε : ℝ} (hε : 0 < ε)
    (hlo : ∀ i, ε ≤ φ |T (x i)|) : False := by
  obtain ⟨B,hB⟩ := h.upper
  let M := 4 * ‖φ‖ * ‖T‖
  refine no_l1 h.blocks B hB (ε^2/(M^2+1)) (by positivity) ?_
  intro s c hc
  have hh := signed_lower (fun i => T (x i)) φ hφ hε hlo s (fun i => Real.sqrt (c i))
    _ (h.operator_bound T s c hc)
  simp only [Real.sq_sqrt (hc _)] at hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun i _ => hc i)] at h₁
  let V := gauge (∑ i ∈ s, c i • v i)
  have hV : 0 ≤ V := gauge_nonneg _
  have h₂ : ε ^ 2 * ∑ i ∈ s, c i ≤ M ^ 2 * V := by
    refine h₁.trans_eq ?_
    change (2 * ‖φ‖ * (‖T‖ * (2 * Real.sqrt V))) ^ 2 = M ^ 2 * V
    rw [show 2 * ‖φ‖ * (‖T‖ * (2 * Real.sqrt V)) = M * Real.sqrt V by unfold M; ring,
      mul_pow,Real.sq_sqrt hV]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  change _ ≤ V * (M^2+1)
  linarith

/-- Bounded sequences whose finite coordinates vanish have small images
against every positive continuous functional on the target lattice. -/
theorem images (P : Profile X) (x : ℕ → X) (hb : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C)
    (hn : CoordNull P x) (T : X →L[ℝ] Y) (φ : StrongDual ℝ Y) (hφ : Monotone φ) :
    Tendsto (fun n => φ |T (x n)|) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  obtain ⟨g,hg,hlarge⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  have hlo (i : ℕ) : ε ≤ φ |T (x (g i))| := by
    have hpos : 0 ≤ φ |T (x (g i))| := (map_zero φ).symm.le.trans (hφ (abs_nonneg _))
    simpa [Real.dist_eq, abs_of_nonneg hpos] using hlarge i
  have hs : Semi (x ∘ g) := by
    refine ⟨ε / (‖φ‖ * ‖T‖ + 1),B,by positivity,fun i => ⟨?_,hB _⟩⟩
    rw [Function.comp_apply,div_le_iff₀ (by positivity)]
    calc
      _ ≤ φ |T (x (g i))| := hlo i
      _ ≤ ‖φ‖ * ‖T (x (g i))‖ := (Real.le_norm_self _).trans
        ((φ.le_opNorm _).trans_eq (by rw [norm_abs_eq_norm]))
      _ ≤ ‖φ‖ * (‖T‖ * ‖x (g i)‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ ≤ _ := by linarith [norm_nonneg (x (g i))]
  have hn' : CoordNull P (x ∘ g) := fun c => (hn c).comp hg
  obtain ⟨q,_,v,hv⟩ := transfer P _ hs hn'
  exact no_persistent_image hv T φ hφ hε (fun i => hlo (q i))

end BL.Q8
end
