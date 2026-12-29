import Lean_Code.CM.Base.Witness
import Lean_Code.CM.Obstruction.Main

/-! Any operator performing the row exchange asymptotically fixes the diagonal.
Split the test into whole past and future pieces before taking norms. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

variable {m : ℕ} {U : X →L[ℝ] X} {V : Y →L[ℝ] Y}

def crossing (m : ℕ) (V : Y →L[ℝ] Y) : Row m →L[ℝ] Row 0 :=
  (read first).comp (V.comp (embed m))

theorem crossing_norm (m : ℕ) (V : Y →L[ℝ] Y) : ‖crossing m V‖ ≤ ‖V‖ := by
  refine ((read first).opNorm_comp_le (V.comp (embed m))).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg (V.comp (embed m))) read_first).trans ?_
  exact (V.opNorm_comp_le (embed m)).trans
    (mul_le_of_le_one_right (norm_nonneg V) (embed_norm m))

theorem crossing_columns (h : ∀ u, V (inc u) = inc (U u)) (m i : ℕ) :
    Tendsto (Row.fst (crossing m V (Row.basis m i))) atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := unit_range m i
  change Tendsto (Row.fst (read first (V (embed m (Row.basis m i))))) _ _
  rw [← hu,h]
  apply decay (C := ‖U u‖)
  intro n
  rw [read_sc,inc_sc,abs_div,abs_of_pos (weight_pos _)]
  exact div_le_div_of_nonneg_right (El.le _ _) (weight_pos n).le

theorem before_error (U : X →L[ℝ] X) (m n : ℕ) :
    root (n+1) * |sc (inc (U (before m n))) (n+1) 0| ≤
      ‖U‖ * (root n / root (n+1)) := by
  rw [← mul_div_assoc,le_div_iff₀' (root_pos _), ← mul_assoc]
  exact (inc_scaled _ _ _).trans ((U.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (before_bound _ _) (norm_nonneg U)))

theorem future_error (V : Y →L[ℝ] Y) (m n : ℕ) :
    root (n+1) * |sc (V (pastRemoved m n)) (n+1) 0| ≤
      ‖V‖ * (root (n+1) / root (n+1+1)) := by
  rw [div_eq_mul_inv,mul_left_comm ‖V‖]
  refine mul_le_mul_of_nonneg_left ?_ (root_pos _).le
  exact (sc_le _ _ _).trans ((V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (future_bound _ _) (norm_nonneg V)))

theorem diagonal_error (h : Sends inc (witness (m+1)) (witness 0) U V) (n : ℕ) :
    |Row.fst (crossing m V (Row.basis m (n+1))) (n+1) - 1| ≤
      ‖U‖ * (root n / root (n+1)) + ‖V‖ * (root (n+1) / root (n+1+1)) := by
  let i := n+1
  let a := sc (V (embed m (Row.basis m i))) i 0
  let b := sc (inc (U (before m n))) i 0
  let c := sc (V (pastRemoved m n)) i 0
  have he : c = valSeq i - b - valSeq i * a := by
    unfold c pastRemoved
    rw [map_sub,map_sub,h.2,h.1,map_smul,sc_sub,sc_sub,witness_sc,if_pos rfl]
    rfl
  have hid : 1 - a = root i * (b+c) := by
    rw [he,valSeq]
    have hi := root_pos i
    field_simp
    ring
  change |a - 1| ≤ _
  rw [abs_sub_comm,hid,abs_mul,abs_of_pos (root_pos _)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le b c) (root_pos i).le).trans
  rw [mul_add]
  exact add_le_add (before_error U m n) (future_error V m n)

theorem crossing_diagonal (h : Sends inc (witness (m+1)) (witness 0) U V) :
    Probe.Diagonal (crossing m V) := by
  refine ⟨crossing_columns h.1 m,Metric.tendsto_nhds.mpr ?_⟩
  have ht := (ratio_root.const_mul ‖U‖).add
    ((ratio_root.comp (tendsto_add_atTop_nat 1)).const_mul ‖V‖)
  simp only [mul_zero,add_zero,Function.comp_def] at ht
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  filter_upwards [eventually_ge_atTop (N+1)] with i hi
  rcases i with _|i
  · omega
  rw [Real.dist_eq]
  exact (diagonal_error h i).trans_lt (hN i (by omega))

theorem lower (m : ℕ) (_hm : 1 ≤ m) : ∃ x y : Y,
    (∀ t : ℝ, 0 < t → K inc t y = K inc t x) ∧
    ∀ U V, Sends inc x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖ := by
  refine ⟨witness (m+1),witness 0,witness_eq _ _,fun U V h => ?_⟩
  have hb := obstruction _ (crossing_diagonal h)
  exact (show (m : ℝ)/100 ≤ (m+1:ℝ)/100 by linarith).trans
    (hb.trans ((crossing_norm m V).trans (le_max_right ..)))

end BL.CM.Base
