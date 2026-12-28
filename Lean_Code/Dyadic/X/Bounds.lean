import Lean_Code.Dyadic.X.Tests
import Lean_Code.Dyadic.Mass

/-! # L² upper bounds, and the gain from a window of levels -/

open Filter Topology MeasureTheory Finset
open scoped BL Classical
noncomputable section
namespace BL.Q8.First
open Stage Spec

theorem active_square (z : SquareSpace) {c : Cell} {k : ℕ} (h : level c ∈ levels k)
    {f : StrongDual ℝ IntegrableSpace} (hf : f ∈ design.check c) :
    (f |toOne 2 z|)^2 ≤ factor k (mesh k)^2 * (∫ t in region c, ‖z t‖^2) := by
  have hn : 0 ≤ ∫ t in region c, ‖z t‖^2 := integral_nonneg fun _ => sq_nonneg _
  rcases cases_active h hf (toOne 2 z) with he|he|⟨A,hA,hsmall,he⟩
  · rw [he]
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
      mul_nonneg (sq_nonneg (factor k (mesh k))) hn
  · rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_left (mass_two c z) (sq_nonneg _)
  · rw [he,mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (mass_small A hA c z
      (limit_pos k).le hsmall) (sq_nonneg _)) ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < width k by exact_mod_cast width_pos k)
    rw [← mul_assoc, factor_sq, factor_sq]
    exact scale_bound k

theorem window_square (z : SquareSpace) (u : Cell → ℝ) (k : ℕ)
    (hu : ∀ c, level c ∈ levels k →
      ∃ f ∈ design.check c, u c = f |toOne 2 z|) :
    ∑ i ∈ cells (levels k), u i ^ 2 ≤ mesh k ^ 2 * ‖z‖^2 := by
  refine sum_window k u _ _ fun n hn => ?_
  rw [← energy_L2 z n, mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨f,hf,he⟩ := hu ⟨n,i⟩ hn
  rw [he]
  exact active_square z hn hf


theorem window_subset (s : Finset Cell) (k : ℕ) :
    s.filter (fun i => level i ∈ levels k) ⊆ cells (levels k) :=
  fun _ h => mem_cells.mpr (mem_filter.mp h).2

theorem square : design.SquareBound := by
  refine ⟨2,fun z s f => ?_⟩
  let u := design.row (toOne 2 z) f
  refine (sq_le_sq₀ (test_nonneg ..) (by positivity)).mp ?_
  rw [test_sq]
  refine le_trans (W_upper ..) ?_
  obtain ⟨r,he⟩ := collect s (fun c => u c ^ 2)
    (fun c _ hn => active c _ (f c).property (toOne 2 z) fun hz =>
      hn (by change u c = 0 at hz; simp [hz]))
  rw [he]
  have h0 : (if root ∈ s then u root ^ 2 else 0) ≤ ‖z‖^2 := by
    split
    · exact pow_le_pow_left₀ (design.row_nn _ _ _)
        ((root_le (f root).property _).trans (toOne_norm _ _)) _
    · positivity
  have he' (k : ℕ) :
      ∑ i ∈ s with level i ∈ levels k, u i ^ 2 ≤ mesh k * ‖z‖ ^ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (window_subset s k)
      (fun i _ _ => sq_nonneg _)) ?_
    have hw := window_square z u k fun c _ => ⟨_,(f c).property,rfl⟩
    exact hw.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [mesh_pos k,Stage.mesh_le k]) (sq_nonneg _))
  refine le_trans (add_le_add h0 (sum_le_sum fun k _ => he' k)) ?_
  rw [← sum_mul]
  have hb : ∑ k ∈ r, mesh k ≤ 2 := by
    simpa [mesh] using mesh_sum r 0 (fun _ _ => Nat.zero_le _)
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z‖)]

theorem group_total (x : X) (k : ℕ) :
    ∑ i ∈ cells (levels k), x.b i ^ 2 ≤ 2 * ‖x‖^2 := by
  refine (W_group _ (width k) (fun _ hi => levels_group (mem_cells.mp hi)) _).trans ?_
  rw [← test_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (test_nonneg ..) (x.test_le _) 2)
    (by norm_num)


theorem energy_bound (x : X) (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {z : IntegrableSpace} (hb : ∀ i, level i ∈ levels k → factor k r * mass i z ≤ x.b i)
    {n : ℕ} (hn : n ≤ first k) :
    r^2 * energy z n ≤ 2 * ‖x‖^2 := by
  refine le_trans ?_ (group_total x k)
  rw [cells_sum]
  calc
    _ = ∑ _ ∈ levels k, factor k r ^ 2 * energy z n := by
      rw [sum_const, levels_card, nsmul_eq_mul, ← mul_assoc, factor_sq]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      refine le_trans (mul_le_mul_of_nonneg_left
        (energy_mono z (hn.trans (mem_Ico.mp hj).1)) (sq_nonneg _)) ?_
      rw [energy, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (factor_nn _ hr) (mass_nonneg ..))
        (hb ⟨j,i⟩ hj) _

theorem end_energy (x : X) (k : ℕ) :
    mesh (k+1)^2 * energy x.val (stop k) ≤ 2 * ‖x‖^2 :=
  energy_bound x (k+1) (mesh_pos _).le (fun _ h => base_le x h) (ordered (Nat.lt_succ_self _))

theorem small_cut (x : X) (k : ℕ) {A : Set unitInterval} (hA : MeasurableSet A)
    (h : μI.real A ≤ limit k * mesh (stop k)) :
    height k * ‖cut hA x.val‖ ≤ 2 * ‖x‖ := by
  have hh (i : Cell) (hi : level i ∈ levels k) :
      factor k (height k) * mass i (cut hA x.val) ≤ x.b i := by
    refine fine_le x hi hA ?_
    exact (measureReal_mono Set.inter_subset_left).trans
      (h.trans (mul_le_mul_of_nonneg_left (mesh_anti (mem_Ico.mp hi).2.le) (limit_pos k).le))
  have he := energy_bound x k (height_pos k).le hh (Nat.zero_le _)
  rw [energy_zero] at he
  apply (sq_le_sq₀ (mul_nonneg (height_pos k).le (norm_nonneg _)) (by positivity)).mp
  rw [mul_pow]
  linarith [sq_nonneg ‖x‖]

end BL.Q8.First
