import Lean_Code.Dyadic.Main
import Lean_Code.Dyadic.Tests

/-!
# Indicators distributed thinly at a deep partition

Before the distinguished window, the earlier amplification factors have
small square sum relative to the current one. After the window, the
relative measure thresholds suppress the amplified terms. The final
tail uses the square-integrable bound alone.
-/

open Filter Topology MeasureTheory Finset
open scoped BL Classical
noncomputable section
namespace BL.Q8.First
open Stage Spec

def Sparse (A : Set unitInterval) (r : ℝ) (n : ℕ) :=
  ∀ i : Node n, μI.real (A ∩ region ⟨n,i⟩) ≤ r * mesh n

variable {A : Set unitInterval} {r : ℝ} {n l k : ℕ}

theorem Sparse.coarser (h : Sparse A r l) (hn : n ≤ l) : Sparse A r n := by
  induction hn using Nat.decreasingInduction with
  | self => exact h
  | of_succ j _ ih =>
    intro i
    rw [region_children, Set.inter_union_distrib_left]
    exact (measureReal_union_le _ _).trans ((add_le_add (ih (leftChild i))
      (ih (rightChild i))).trans_eq (by rw [mesh_succ]; ring))

theorem Sparse.measure (h : Sparse A r l) : μI.real A ≤ r := by
  simpa only [region_root,Set.inter_univ,mesh,pow_zero,mul_one] using
    h.coarser (Nat.zero_le _) 0

def indicator (hA : MeasurableSet A) : X := embed square (indicLp 2 hA)

theorem indicator_val (hA : MeasurableSet A) : (indicator hA).val = indicLp 1 hA :=
  Lp.ext ((toOne_ae 2 _).trans ((indicLp_ae 2 hA).trans (indicLp_ae 1 hA).symm))

theorem indicator_one (hA : MeasurableSet A) :
    ‖indicLp 1 hA‖ = μI.real A := by
  simp [indicLp,norm_indicatorConstLp,μI]

theorem indicator_sq (hA : MeasurableSet A) :
    ‖indicLp 2 hA‖ ^ 2 = μI.real A := by
  rw [indicLp,norm_indicatorConstLp (by norm_num) (by simp),norm_one,one_mul]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg, μI]


theorem cut_indicator {B : Set unitInterval} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    cut hB (indicLp 1 hA) = indicLp 1 (hB.inter hA) := by
  rw [← cut_one, cut_inter, cut_one]

theorem indicator_mass (hA : MeasurableSet A) {c : Cell}
    (hr : μI.real (A ∩ region c) ≤ r * mesh c.1) :
    mass c (indicLp 1 hA) ≤ r * Real.sqrt (mesh c.1) := by
  rw [mass,cut_indicator,indicator_one,Set.inter_comm]
  exact (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _)).trans_eq (by
    rw [mul_div_assoc,Real.div_sqrt])

theorem indicator_window (hA : MeasurableSet A) (hs : Sparse A (δ k) l)
    (j : ℕ) (hj : stop j ≤ l) (hr : mesh j * δ k ≤ r)
    (hh : height j * δ k ≤ r ∨ height j * limit j ≤ r) :
    ∑ i ∈ cells (levels j), (indicator hA).b i ^ 2 ≤ r^2 := by
  have he {c : Cell} (hi : level c ∈ levels j) :
      (indicator hA).b c ≤ factor j r * Real.sqrt (mesh c.1) := by
    have hc : μI.real (A ∩ region c) ≤ δ k * mesh c.1 :=
      hs.coarser ((mem_Ico.mp hi).2.le.trans hj) c.2
    have hu (b a : ℝ) (hb : 0 ≤ b) (ha : b*a ≤ r) {z : IntegrableSpace}
        (hz : mass c z ≤ a * Real.sqrt (mesh c.1)) :
        factor j b * mass c z ≤ factor j r * Real.sqrt (mesh c.1) := by
      refine (mul_le_mul_of_nonneg_left hz (factor_nn _ hb)).trans ?_
      rw [← mul_assoc,show factor j b * a = factor j (b*a) by unfold factor; ring]
      exact mul_le_mul_of_nonneg_right (factor_mono j ha) (Real.sqrt_nonneg _)
    apply Spec.Space.b_le
    intro f hf
    rw [indicator_val]
    rcases cases_active hi hf (indicLp 1 hA) with he|he|⟨B,hB,hsmall,he⟩
    · rw [he]
      exact mul_nonneg (factor_nn j ((mul_pos (mesh_pos _) (δ_pos _)).le.trans hr))
        (Real.sqrt_nonneg _)
    · rw [he]
      exact hu _ _ (mesh_pos _).le hr (indicator_mass hA hc)
    · rw [he]
      rcases hh with hh | hh
      · exact hu _ _ (height_pos _).le hh
          ((mass_cut hB _ _).trans (indicator_mass hA hc))
      · rw [cut_indicator]
        exact hu _ _ (height_pos _).le hh (indicator_mass _
          ((measureReal_mono (Set.inter_subset_inter Set.inter_subset_left Set.Subset.rfl)).trans hsmall))
  refine le_trans (sum_window j _ r 1 ?_) (mul_one _).le
  intro m hm
  refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (Space.b_nn (indicator hA) ⟨m,i⟩)
    (he hm) 2)).trans_eq ?_
  simp only [mul_pow,Real.sq_sqrt (mesh_pos _).le,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  rw [mul_left_comm,two_pow_mul_mesh,mul_one]


theorem full_square (z : SquareSpace) (j : ℕ) :
    ∑ i ∈ cells (levels j), (embed square z).b i ^ 2 ≤ mesh j ^ 2 * ‖z‖^2 := by
  refine sum_window j _ _ _ fun n hn => ?_
  rw [← energy_L2 z n, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hnn : 0 ≤ factor j (mesh j) ^ 2 * ∫ t in region ⟨n,i⟩, ‖z t‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  rw [← Real.le_sqrt (Space.b_nn ..) hnn]
  exact Space.b_le _ _ fun f hf => Real.le_sqrt_of_sq_le (active_square z hn hf)

theorem deep_exists (k : ℕ) : ∃ n : ℕ, k < n ∧ mesh n ≤ δ k ^ 2 :=
  ((eventually_gt_atTop k).and (mesh_tendsto.eventually_lt_const
    (pow_pos (δ_pos k) 2))).exists.imp fun _ h => ⟨h.1,h.2.le⟩

def deep (k : ℕ) := (deep_exists k).choose
def depth (k : ℕ) := Stage.first (deep k)

theorem earlier (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k))
    {j : ℕ} (hj : j ≤ k) :
    ∑ i ∈ cells (levels j), (indicator hA).b i ^ 2 ≤ (height j * δ k)^2 :=
  indicator_window hA hs j (ordered (hj.trans_lt (deep_exists k).choose_spec.1))
    (mul_le_mul_of_nonneg_right ((Stage.mesh_le _).trans (height_ge _)) (δ_pos _).le)
    (.inl le_rfl)

theorem later (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k))
    {j : ℕ} (hj : k < j) :
    ∑ i ∈ cells (levels j), (indicator hA).b i ^ 2 ≤ mesh j * δ k ^ 2 := by
  rcases lt_or_ge j (deep k) with he|he
  · have hh := indicator_window hA hs j (ordered he) le_rfl (.inr (future hj))
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by nlinarith [Stage.mesh_le j,mesh_pos j])
      (sq_nonneg _))
  · refine (full_square (indicLp 2 hA) j).trans ?_
    rw [indicator_sq]
    have hm : mesh j ≤ δ k ^ 2 := (mesh_anti he).trans (deep_exists k).choose_spec.2
    exact (mul_le_of_le_one_right (sq_nonneg _) measureReal_le_one).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hm (mesh_pos _).le)


theorem total (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k))
    (s : Finset Cell) (p : ℕ) (hp : k ≤ p)
    (hu : ∀ i ∈ s, level i ∈ levels k → k < p) :
    ∑ i ∈ s, (indicator hA).b i ^ 2 ≤ ((∑ j ∈ range p, height j ^ 2) + 3) * δ k ^ 2 := by
  let x := indicator hA
  obtain ⟨r,he⟩ := collect s (fun i => x.b i ^ 2)
    fun i _ hn => b_active (x := x) (fun hz => hn (by simp [hz]))
  rw [he]
  have hb (j : ℕ) :
      ∑ i ∈ s with level i ∈ levels j, x.b i ^ 2 ≤
        (if j < p then height j ^ 2 else 0) * δ k ^ 2 + mesh j * δ k ^ 2 := by
    have hu' := sum_le_sum_of_subset_of_nonneg (f := fun i => x.b i ^ 2)
      (window_subset s j) (fun _ _ _ => sq_nonneg _)
    rcases le_or_gt j k with hj|hj
    · by_cases hl : j < p
      · rw [if_pos hl, ← mul_pow]
        exact (hu'.trans (earlier hA hs hj)).trans
          (le_add_of_nonneg_right (mul_nonneg (mesh_pos _).le (sq_nonneg _)))
      have eq : j = k := by omega
      subst j
      rw [if_neg hl,zero_mul,zero_add]
      refine le_trans (le_of_eq (sum_eq_zero ?_)) (mul_nonneg (mesh_pos _).le (sq_nonneg _))
      intro i hi
      exact False.elim (hl (hu i (mem_filter.mp hi).1 (mem_filter.mp hi).2))
    · exact (hu'.trans (later hA hs hj)).trans (le_add_of_nonneg_left (by split <;> positivity))
  have hr : (if root ∈ s then x.b root ^ 2 else 0) ≤ δ k ^ 2 := by
    split
    · rw [b_root,indicator_val,indicator_one]
      exact pow_le_pow_left₀ measureReal_nonneg hs.measure _
    · positivity
  refine le_trans (add_le_add hr (sum_le_sum (fun j _ => hb j))) ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter]
  have h₁ : ∑ j ∈ r with j < p, height j ^ 2 ≤ ∑ j ∈ range p, height j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ => sq_nonneg _)
  have h₂ : ∑ j ∈ r, mesh j ≤ 2 := by
    simpa [mesh] using mesh_sum r 0 (fun _ _ => Nat.zero_le _)
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (δ k)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (δ k))]


def probe (k : ℕ) (hA : MeasurableSet A) := (δ k * height k)⁻¹ • indicator hA

theorem scaled (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k))
    (s : Finset Cell) (p : ℕ) (hp : k ≤ p)
    (hu : ∀ i ∈ s, level i ∈ levels k → k < p)
    {C : ℝ} (hc : (∑ j ∈ range p, height j ^ 2) + 3 ≤ C * height k ^ 2) :
    ∑ i ∈ s, (probe k hA).b i ^ 2 ≤ C := by
  have he := total hA hs s p hp hu
  have ht := he.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hd := mul_pos (δ_pos k) (height_pos k)
  simp only [probe,Space.b_smul,abs_of_pos (inv_pos.mpr hd),mul_pow,← mul_sum,
    inv_pow]
  rw [← mul_pow,inv_mul_le_iff₀ (pow_pos hd 2)]
  exact ht.trans_eq (by ring)

theorem scaled_all (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k)) (s : Finset Cell) :
    ∑ i ∈ s, (probe k hA).b i ^ 2 ≤ 5 := by
  refine scaled hA hs s (k+1) (Nat.le_succ _) (fun _ _ _ => Nat.lt_succ_self _) ?_
  nlinarith [height_sum k,height_ge k]

theorem scaled_norm (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k)) :
    ‖probe k hA‖ ≤ 3 := by
  refine Space.norm_le_of_test fun s => ?_
  rw [test, Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 3)]
  exact (W_upper ..).trans ((scaled_all hA hs s).trans (by norm_num))

theorem off_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ j ∈ range k, height j ^ 2) + 3 ≤ ε * height k ^ 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (5/ε)),
    eventually_gt_atTop 0] with k hk hk'
  cases k with
  | zero => omega
  | succ k =>
    rw [height_succ, mul_pow, ← mul_assoc]
    have he : 5 ≤ ε * ((k:ℝ) + 2)^2 := by
      have hh := (div_le_iff₀ hε).mp hk
      rw [Nat.cast_succ] at hh
      nlinarith [mul_le_mul_of_nonneg_left
        (show (k:ℝ)+1 ≤ (k+2:ℝ)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hε.le]
    exact (show (∑ j ∈ range (k+1),height j ^ 2) + 3 ≤ 5 * height k ^ 2 by
      nlinarith [height_sum k,height_ge k]).trans
        (mul_le_mul_of_nonneg_right he (sq_nonneg _))


theorem val_small (hA : MeasurableSet A) (hs : Sparse A (δ k) (depth k)) :
    ‖(probe k hA).val‖ ≤ (height k)⁻¹ := by
  have hd := mul_pos (δ_pos k) (height_pos k)
  rw [probe,Space.val_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    indicator_val,indicator_one,inv_mul_le_iff₀ hd,mul_assoc,mul_inv_cancel₀ (height_pos k).ne',
    mul_one]
  exact hs.measure

theorem thin (S : ℕ → Set unitInterval) (hS : ∀ i, MeasurableSet (S i))
    (hs : ∀ k, Sparse (S k) (δ k) (depth k)) :
    Q3.TestSeq design.profile (fun k => probe k (hS k)) := by
  let x (k) := probe k (hS k)
  have hb : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C := ⟨3, fun k => scaled_norm _ (hs k)⟩
  have hv : Tendsto (fun k => ‖(x k).val‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => val_small _ (hs k))
      (tendsto_inv_atTop_zero.comp height_tendsto)
  refine Q3.TestSeq.of_group _ x hb (regular _ hb hv)
    width width_strict.tendsto_atTop 5 (by norm_num)
    (Eventually.of_forall fun i s _ => scaled_all _ (hs i) s) ?_
  intro ε hε
  filter_upwards [off_small ε hε] with i hi
  intro s hu
  exact scaled _ (hs i) s i le_rfl (fun c h h' => (hu c h (levels_group h')).elim) hi

end BL.Q8.First
