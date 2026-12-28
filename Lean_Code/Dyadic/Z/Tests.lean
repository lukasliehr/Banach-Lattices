import Lean_Code.Dyadic.Z.Moments

/-! # The second function lattice, defined by local powers -/

open MeasureTheory Finset
open scoped BL ENNReal Classical
noncomputable section
namespace BL.Q6
open Q8 Stage Spec

def weightAt (k : ℕ) (c : Cell) :=
  factor k (mesh k) * coeffAt (power k) c

theorem weightAt_pos (k : ℕ) (c : Cell) : 0 < weightAt k c :=
  mul_pos (div_pos (mesh_pos _) (Real.sqrt_pos.mpr (by exact_mod_cast width_pos k)))
    (coeffAt_pos ..)

def zTests (c : Cell) : Set (StrongDual ℝ IntegrableSpace) :=
  {f | f = 0 ∨ (c = root ∧ f = F8.integral μI) ∨ ∃ k, level c ∈ levels k ∧
    ∃ g ∈ polar (ENNReal.ofReal (power k)),
      f = weightAt k c • g.comp (cut (region_measurable c))}

def design : Spec where
  check := zTests
  zero _ := Or.inl rfl
  mono := by
    rintro c _ (rfl | ⟨_,rfl⟩ | ⟨k,_,g,hg,rfl⟩)
    · exact fun _ _ _ => le_rfl
    · exact F8.integral_mono _
    · exact fun _ _ h => mul_le_mul_of_nonneg_left (hg.1 ((cut_band _).mono h))
        (weightAt_pos _ _).le
  first := Or.inr (Or.inl ⟨rfl,rfl⟩)

abbrev Z := design.Space

theorem root_estimate {f : StrongDual ℝ IntegrableSpace} (hf : f ∈ design.check root)
    (x : IntegrableSpace) : f |x| ≤ ‖x‖ := by
  rcases hf with rfl | ⟨_,rfl⟩ | ⟨_,hk,_⟩
  · exact norm_nonneg _
  · exact (F8.integral_abs _).le
  · exact ((lt_irrefl 0) (pos_of_level hk)).elim

theorem b_root (x : Z) : x.b root = ‖x.val‖ := by
  refine le_antisymm (x.b_le root fun _ hf => root_estimate hf _) ?_
  simpa only [F8.integral_abs] using x.check_le_b design.first

theorem active (c : Cell) (f : StrongDual ℝ IntegrableSpace)
    (hf : f ∈ design.check c) (x : IntegrableSpace) (hn : f |x| ≠ 0) :
    c = root ∨ ∃ k, level c ∈ levels k := by
  rcases hf with rfl | ⟨he,_⟩ | ⟨k,hk,_⟩
  · exact (hn rfl).elim
  · exact .inl he
  · exact .inr ⟨k,hk⟩

theorem b_active (x : Z) (c : Cell) (hn : x.b c ≠ 0) :
    c = root ∨ ∃ k, level c ∈ levels k := by
  by_contra he
  apply hn
  refine le_antisymm (x.b_le c fun f hf => ?_) (x.b_nn _)
  exact (by_contra fun h => he (active _ _ hf _ (ne_of_gt (not_le.mp h))))


theorem row_upper (x : IntegrableSpace) {c : Cell} {k : ℕ} (h : level c ∈ levels k)
    (hx : HasPower (power k) x) {f : StrongDual ℝ IntegrableSpace} (hf : f ∈ design.check c) :
    f |x| ≤ factor k (mesh k) * localMass (power k) c x := by
  rcases hf with rfl | ⟨rfl,_⟩ | ⟨j,hj,g,hg,rfl⟩
  · exact mul_nonneg (factor_nn _ (mesh_pos _).le) (localMass_nn ..)
  · exact ((lt_irrefl 0) (pos_of_level h)).elim
  obtain rfl := Stage.unique hj h
  have he := (polar_bound (ENNReal.one_le_ofReal.mpr (power_one j).le)
    (cut (region_measurable c) x) (show 0 ≤ (cellLp (power j) c x).toReal from
      ENNReal.toReal_nonneg)).mp
      (by rw [cellLp_cut,ENNReal.ofReal_toReal (cellLp_finite hx c)]) g hg
  rw [smul_apply, ContinuousLinearMap.comp_apply, cut_abs, smul_eq_mul,
    localMass_eq (power_pos _) hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (weightAt_pos _ _).le

theorem cell_bound (x : Z) (c : Cell) (k : ℕ) (h : level c ∈ levels k) :
    cellLp (power k) c x.val ≤ ENNReal.ofReal (x.b c / weightAt k c) := by
  rw [← cellLp_cut]
  apply (polar_bound (ENNReal.one_le_ofReal.mpr (power_one _).le) _
    (div_nonneg (x.b_nn _) (weightAt_pos ..).le)).mpr
  intro g hg
  have hf : weightAt k c • g.comp (cut (region_measurable c)) ∈ design.check c :=
    Or.inr (Or.inr ⟨k,h,g,hg,rfl⟩)
  rw [le_div_iff₀ (weightAt_pos ..),mul_comm]
  have he := x.check_le_b hf
  rw [smul_apply,ContinuousLinearMap.comp_apply,cut_abs,smul_eq_mul] at he
  exact he


theorem has_power (k : ℕ) (x : Z) : HasPower (power k) x.val := by
  let n := Stage.first k
  have hn : n ∈ levels k := mem_Ico.mpr ⟨le_rfl,first_lt_stop _⟩
  have hh (i : Node n) : MemLp ((region ⟨n,i⟩).indicator (⇑x.val))
      (ENNReal.ofReal (power k)) μI := by
    rw [memLp_indicator_iff_restrict (region_measurable _)]
    exact ⟨(Lp.aestronglyMeasurable _).restrict,
      (cell_bound x ⟨n,i⟩ k hn).trans_lt ENNReal.ofReal_lt_top⟩
  have he := memLp_finsetSum univ fun i _ => hh i
  refine (memLp_congr_ae (Filter.Eventually.of_forall ?_)).mp he
  intro t
  rw [sum_eq_single_of_mem (address n t) (mem_univ _)]
  · exact Set.indicator_of_mem (mem_address n t) _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => hj ((address_eq_iff _ _ _).mpr h).symm) _

theorem b_eq (x : Z) (c : Cell) (k : ℕ) (h : level c ∈ levels k) :
    x.b c = factor k (mesh k) * localMass (power k) c x.val := by
  have hx := has_power k x
  refine le_antisymm (x.b_le _ fun _ hf => row_upper _ h hx hf) ?_
  have hb := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (x.b_nn c) (weightAt_pos _ _).le) (cell_bound x c k h)
  rw [localMass_eq (power_pos k) hx, ← mul_assoc, mul_comm]
  exact (le_div_iff₀ (weightAt_pos ..)).mp hb


theorem local_design : design.Local := by
  intro x i hi
  by_contra hn
  rcases b_active x i hn with rfl | ⟨k,hk⟩
  · have he : x.val = 0 := by
      refine Eq.trans ?_ hi
      apply Lp.ext
      filter_upwards [cut_ae (region_measurable root) x.val] with t ht
      rw [ht,Set.indicator_of_mem (show t ∈ region root by simp [root])]
    exact hn (by rw [b_root,he,norm_zero])
  · apply hn
    rw [b_eq x i k hk, localMass_eq (power_pos _) (has_power k x),
      ← cellLp_cut,hi,eLpNorm_congr_ae (Lp.coeFn_zero ℝ 1 μI)]
    simp

theorem square_window (z : SquareSpace) (f : design.Pick) (k : ℕ) :
    ∑ i ∈ cells (levels k), design.row (toOne 2 z) f i ^ 2 ≤ mesh k ^ 2 * ‖z‖^2 := by
  refine sum_window k _ _ _ fun n hn => ?_
  rw [← energy_L2 z n,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let c : Cell := ⟨n,i⟩
  have ht := row_upper _ (c := c) hn (power_of_two z k) (f c).property
  refine (pow_le_pow_left₀ (design.row_nn _ f c) ht 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := localMass_mono (power_pos k) (show power k ≤ 2 by linarith [power_le k])
    (two_power z) c
  refine (pow_le_pow_left₀ (localMass_nn ..) he 2).trans ?_
  rw [localMass_two]
  exact le_of_eq (integral_congr_ae (by
    filter_upwards [ae_restrict_of_ae (toOne_ae 2 z)] with t ht
    rw [ht]))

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
        ((root_estimate (f root).property _).trans (toOne_norm _ _)) _
    · positivity
  have he' (k : ℕ) :
      ∑ i ∈ s with level i ∈ levels k, u i ^ 2 ≤ mesh k * ‖z‖ ^ 2 := by
    have hc : s.filter (fun i => level i ∈ levels k) ⊆ cells (levels k) :=
      fun _ h => mem_cells.mpr (mem_filter.mp h).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => sq_nonneg _)) ?_
    exact (square_window z f k).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [mesh_pos k,Stage.mesh_le k]) (sq_nonneg _))
  refine le_trans (add_le_add h0 (sum_le_sum fun k _ => he' k)) ?_
  rw [← sum_mul]
  have hb : ∑ k ∈ r, mesh k ≤ 2 := by
    simpa [mesh] using mesh_sum r 0 (fun _ _ => Nat.zero_le _)
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z‖)]

end BL.Q6
