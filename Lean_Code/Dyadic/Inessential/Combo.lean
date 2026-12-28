import Lean_Code.Dyadic.Tests

/-! # Lifting long averages from the retained coordinates -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q3.Select
open BL.Q8 BL.Q8.Transfer

/-- Standalone scalar estimate at a single cell. -/
theorem single_le (b : Cell → ℝ) (c : Cell) (_hc : 0 ≤ b c) :
    b c ≤ 2 * test {c} b := by
  have he := test_sq {c} b
  rw [W,sum_singleton,gauge_smul,abs_of_nonneg (sq_nonneg _)] at he
  have hl := mul_le_mul_of_nonneg_left (weight_lower c) (sq_nonneg (b c))
  nlinarith [test_nonneg {c} b]

theorem scalar_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Profile X) (x : X) (c : Cell) : P.b x c ≤ 2 * ‖x‖ :=
  (single_le _ _ (P.nonneg _ _)).trans (mul_le_mul_of_nonneg_left
    (P.test_le _ _) (by norm_num))

private theorem combo_indices {v : ℕ → Vec} {n : ℕ} {u : Vec} (h : TailCombo v n u) :
    ∃ (I : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ I, n ≤ i) ∧
      (∀ i, 0 ≤ c i) ∧ u = ∑ i ∈ I, c i • v i := by
  obtain ⟨s,a,ha,rfl⟩ := h
  refine ⟨s.image (fun i => n+i),fun i => a (i-n),?_,fun i => ha _,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    omega
  · rw [sum_image (by exact fun i _ j _ he => Nat.add_left_cancel he)]
    simp

/-- One can lift a good average to square-root coefficients. Their size is
bounded uniformly in the length by the lower bound for retained blocks. -/
theorem choose_combo {v : ℕ → Vec} (hb : Blocks v) (hp : Positive v) (hl : Lower v) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∃ (I : Finset ℕ) (c : ℕ → ℝ),
      (∀ i ∈ I, n ≤ i) ∧ (∀ i ∈ I, |c i| ≤ M) ∧
      Average (∑ i ∈ I, c i ^ 2 • v i) (n+1) 1 ∧
      1/2 ≤ gauge (∑ i ∈ I, c i ^ 2 • v i) := by
  have hne := hl.nonzero
  obtain ⟨a,ha,hl⟩ := hl
  refine ⟨Real.sqrt (1/a),by positivity,?_⟩
  intro n
  obtain ⟨y,hy⟩ := finite_blocks v hb hp hne n (n+1)
  have havg := hy.average (Nat.succ_pos n)
  obtain ⟨I,b,hI,hb₀,he⟩ := combo_indices hy.mean_combo
  let c := fun i => Real.sqrt (b i)
  have hsq (i) : c i ^ 2 = b i := Real.sq_sqrt (hb₀ i)
  refine ⟨I,c,hI,?_,?_,?_⟩
  · intro i hi
    have hu := gauge_mono (smul_nonneg (hb₀ i) (hp i))
      (single_le_sum (f := fun j => b j • v j)
        (fun j _ => smul_nonneg (hb₀ j) (hp j)) hi)
    rw [← he,gauge_smul,abs_of_nonneg (hb₀ i)] at hu
    change |Real.sqrt (b i)| ≤ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ ha]
    exact (mul_le_mul_of_nonneg_left (hl i) (hb₀ i)).trans (hu.trans havg.bound)
  · simpa only [hsq,← he] using havg
  · simpa only [hsq,← he] using hy.mean_lower (Nat.succ_pos n)


theorem tail_cost (M : ℝ) (hM : 0 < M) (n : ℕ) (I : Finset ℕ)
    (c : ℕ → ℝ) (hI : ∀ i ∈ I, n ≤ i) (hc : ∀ i ∈ I, |c i| ≤ M)
    (δ : ℕ → ℝ) (hδ : ∀ i, δ i ≤ (1/2 : ℝ)^i) :
    ∑ i ∈ I, |c i| * δ i ≤ 2 * M * (1/2 : ℝ)^n := by
  let t := I.image (fun i => i-n)
  have hs : ∑ j ∈ t, (1/2:ℝ)^j ≤ 2 := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).sum_le_tsum t (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at h
    linarith
  calc
    _ ≤ ∑ i ∈ I, M * (1/2 : ℝ)^i := sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hc i hi) (by positivity))
    _ = M * (1/2 : ℝ)^n * ∑ j ∈ t, (1/2 : ℝ)^j := by
      unfold t
      rw [sum_image, mul_sum]
      · refine sum_congr rfl fun i hi => ?_
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (hI _ hi)]
      · intro i hi j hj he
        have h₁ := hI i hi
        have h₂ := hI j hj
        dsimp only at he
        omega
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ M * (1/2:ℝ)^n)).trans_eq
      (by ring)


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (P : Profile X) (x : ℕ → X) (F : ℕ → Finset Cell)

theorem main_vec (I : Finset ℕ) (a : ℕ → ℝ) (ho : Ordered F) :
    W (I.biUnion F) (main P x F I a) = ∑ i ∈ I, a i^2 • retained P x F i := by
  rw [W,sum_biUnion (ho.disjoint (s := I))]
  refine sum_congr rfl fun i hi => ?_
  rw [retained,W,smul_sum]
  exact sum_congr rfl fun c hc => by
    rw [main_at P x F a ho.disjoint hi hc,mul_pow,sq_abs,mul_smul]

theorem main_dom (I : Finset ℕ) (a : ℕ → ℝ) (s : Finset Cell) (ho : Ordered F) :
    W s (main P x F I a) ≤ ∑ i ∈ I, a i^2 • retained P x F i := by
  let U := I.biUnion F
  have he : W s (main P x F I a) =
      W (s.filter (fun c => c ∈ U)) (main P x F I a) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc h
    rw [main_off P x F a (fun h' => h (mem_filter.mpr ⟨hc,h'⟩))]
    simp
  rw [he,← main_vec P x F I a ho]
  exact W_subset (fun c h => (mem_filter.mp h).2) _

private theorem cmp_test (I : Finset ℕ) (a : ℕ → ℝ) (s : Finset Cell)
    (ho : Ordered F) (herr : ∀ i, Omitted P (x i) (F i) (budget 1 i)) :
    test s (P.b (∑ i ∈ I, a i • x i) - main P x F I a) ≤ ∑ i ∈ I, |a i| * budget 1 i :=
  (test_mono Subset.rfl (fun c _ => (difference P x F I a ho.disjoint c).trans
    (le_abs_self _))).trans (test_noise P x F I a _ s herr)

private theorem main_late (c : Cell) (ho : Ordered F) :
    ∀ᶠ i in atTop, c ∉ F i := by
  by_cases h : ∃ i, c ∈ F i
  · obtain ⟨i,hi⟩ := h
    filter_upwards [eventually_gt_atTop i] with j hj
    exact fun h => lt_irrefl _ (ho i j hj c hi c h)
  · push Not at h
    exact Eventually.of_forall h

/-- Select bounded vectors in the approximate kernel which form a test
sequence. The transferred sums use square roots of the coefficients. -/
theorem approximate (A : X →L[ℝ] X) (ho : Ordered F)
    (herr : ∀ i, Omitted P (x i) (F i) (budget 1 i))
    (htr : Tracks x (retained P x F))
    (hA : ∀ i, ‖A (x i)‖ ≤ (1/2:ℝ)^i) :
    ∃ z, TestSeq P z ∧ (∀ n, 1/4 ≤ ‖z n‖) ∧ Tendsto (fun n => ‖A (z n)‖) atTop (𝓝 0) := by
  obtain ⟨M,hM,hsel⟩ := choose_combo htr.blocks htr.positive htr.lower
  choose I a hI ha havg hlo using hsel
  let z (n : ℕ) := ∑ i ∈ I n, a n i • x i
  let y (n : ℕ) := main P x F (I n) (a n)
  have hz (n) : ‖z n‖ ≤ 2 := by
    have hu := (htr.le (I n) (a n)).trans (mul_le_mul_of_nonneg_left
      (havg n).bound (by norm_num))
    change ‖z n‖ ^ 2 ≤ 4 * (1:ℝ) at hu
    nlinarith
  let δ (n : ℕ) := 2*M*(1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*M)
    rw [mul_zero] at ht
    exact ht
  have hs (n : ℕ) (s : Finset Cell) : test s (P.b (z n) - y n) ≤ δ n :=
    (cmp_test P x F _ _ s ho herr).trans
      (tail_cost M hM n _ _ (hI n) (ha n) _ fun i =>
        mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ) / 8 ≤ 1))
  refine ⟨z,⟨⟨2,hz⟩,?_,1,zero_le_one,?_⟩,?_,?_⟩
  · intro c
    have he := hd.const_mul 2
    rw [mul_zero] at he
    refine squeeze_zero' (Eventually.of_forall fun _ => P.nonneg _ _) ?_ he
    obtain ⟨m,hm⟩ := eventually_atTop.mp (main_late F c ho)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hy : y n c = 0 := by
      apply main_off
      intro h
      obtain ⟨i,hi,hic⟩ := mem_biUnion.mp h
      exact hm _ (hn.trans (hI n i hi)) hic
    have heq : (P.b (z n) - y n) c = P.b (z n) c := by rw [Pi.sub_apply,hy,sub_zero]
    have hpos : 0 ≤ (P.b (z n) - y n) c := heq.ge.trans' (P.nonneg _ _)
    exact heq.ge.trans ((single_le _ _ hpos).trans
      (mul_le_mul_of_nonneg_left (hs n _) (by norm_num)))
  · intro k ε hε
    have ht := hd.const_mul 3
    rw [mul_zero] at ht
    filter_upwards [eventually_ge_atTop k,ht.eventually_lt_const hε] with n hn he
    intro s
    have hsel' : Average (W s (y n)) (n+1) 1 :=
      (havg n).restrict (W_nonneg _ _) (main_dom P x F _ _ s ho)
    refine ⟨n+1,_,by omega,hsel',?_⟩
    have hu : test s (y n) ≤ 1 := by
      apply (sq_le_sq₀ (test_nonneg ..) zero_le_one).mp
      rw [test_sq,one_pow]
      exact hsel'.bound
    refine (W_lip s _ _).trans ((mul_le_mul (b := 3) ?_ (hs n s)
      (test_nonneg _ _) (by norm_num)).trans he.le)
    linarith [(P.test_le (z n) s).trans (hz n)]
  · intro n
    have h := (hlo n).trans (htr.ge (I n) (a n))
    change (1:ℝ)/2 ≤ 4 * ‖z n‖ ^ 2 at h
    nlinarith [norm_nonneg (z n)]
  · refine squeeze_zero (fun _ => norm_nonneg _) ?_ hd
    intro n
    unfold z
    rw [map_sum]
    refine (norm_sum_le ..).trans ?_
    simp only [map_smul,norm_smul,Real.norm_eq_abs]
    exact tail_cost M hM n _ _ (hI n) (ha n) (fun i => ‖A (x i)‖) hA

end BL.Q3.Select
end
