import Lean_Code.Preduals.Detection.Signs

/-!
# Each positive evaluation detects countably many array coordinates

The signed bound for a family of m⁴ coordinate vectors grows at most
linearly in m. The order estimate for the sum of their moduli adds a
factor m². Uniform positive evaluation on all those moduli would grow
like m⁴.
-/

open Filter Topology Finset
open scoped BL Classical
noncomputable section

namespace BL.A3.Detection

variable {D : Coordinate} {K : Type} {c : Coloring D K}

/-- The fourth-power upper bound for signed sums on distinct coordinates. -/
theorem signed_insert (c : Coloring D K) {j : ℕ → K} (hj : Function.Injective j)
    (x : ℕ → D.E) (hx : ∀ i, ‖x i‖ ≤ 1) (m : ℕ)
    (s : Finset ℕ) (hs : s ⊆ range (m ^ 4)) (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
    ‖∑ i ∈ s, e i • Arrays.insert c (j i) (x i)‖ ≤ (m : ℝ) := by
  let v := ∑ i ∈ s, e i • Arrays.insert c (j i) (x i)
  have heq (k : K) :
      v.val k = ∑ i ∈ s, e i • (Pi.single (j i) (x i) : K → D.E) k := by
    simp only [v, Arrays.val_sum, Finset.sum_apply, Arrays.val_smul, Pi.smul_apply,
      Arrays.insert_val]
  have hoff (k : K) (hk : k ∉ s.image j) : v.val k = 0 := by
    rw [heq]
    apply sum_eq_zero
    intro i hi
    rw [Pi.single_eq_of_ne (show k ≠ j i from fun h => hk (mem_image.mpr ⟨i, hi, h.symm⟩)),
      smul_zero]
  have hon (k : K) (hk : k ∈ s.image j) : ‖v.val k‖ ≤ 1 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    rw [heq, sum_eq_single_of_mem i hi, Pi.single_eq_same, norm_smul, Real.norm_eq_abs]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (he _)).trans (hx _)
    · intro l _ hl
      rw [Pi.single_eq_of_ne (show j i ≠ j l from hj.ne hl.symm), smul_zero]
  change ‖v‖ ≤ _
  apply Arrays.norm_le_of_energy (by positivity)
  intro q
  refine (q.upper v.val (s.image j) hoff).trans ?_
  have hsum : ∑ k ∈ s.image j, ‖v.val k‖ ^ 4 ≤ (m : ℝ)^4 := by
    calc
      _ ≤ ∑ _k ∈ s.image j, (1 : ℝ) ^ 4 :=
        sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hon k hk) _
      _ = (s.card : ℝ) := by simp [card_image_of_injective _ hj]
      _ ≤ _ := by exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  exact (pow_le_pow_left₀ (by positivity) hsum 2).trans_eq (by rw [← pow_mul])

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

theorem finite_hits (T : Arrays c →L[ℝ] StrongDual ℝ Y) (z : Y) {ε : ℝ} (hε : 0 < ε) :
    {i : K | ∃ x : D.E, ‖x‖ ≤ 1 ∧ ε ≤ |T (Arrays.insert c i x)| z}.Finite := by
  let S := {i : K | ∃ x : D.E, ‖x‖ ≤ 1 ∧ ε ≤ |T (Arrays.insert c i x)| z}
  by_contra hinf
  let a := Set.Infinite.natEmbedding S hinf
  let j : ℕ → K := fun i => (a i).val
  have hj : Function.Injective j := fun _ _ he => a.injective (Subtype.ext he)
  choose x hx hv using fun n => (a n).property
  let v (i : ℕ) := T (Arrays.insert c (j i) (x i))
  have hl (i : ℕ) : ε ≤ |v i| z := hv i
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖T‖ * ‖z‖ / ε)
  have hmpos : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hb (s : Finset ℕ) (hs : s ⊆ range (m ^ 4)) (e : ℕ → ℝ)
      (he : ∀ i, |e i| ≤ 1) : ‖∑ i ∈ s, e i • v i‖ ≤ ‖T‖ * m := by
    simpa only [v, map_sum, map_smul] using T.le_opNorm_of_le (signed_insert c hj x hx m s hs e he)
  have hnorm := signed_prefix v (m ^ 4) _ hb
  rw [Nat.cast_pow, show (m : ℝ) ^ 4 = ((m : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    at hnorm
  have he : (m : ℝ)^4 * ε ≤ ((m : ℝ)^2 * (2 * (‖T‖ * m))) * ‖z‖ := by
    calc
      _ = ∑ _i ∈ range (m ^ 4), ε := by simp
      _ ≤ ∑ i ∈ range (m ^ 4), |v i| z := sum_le_sum fun i _ => hl i
      _ = (∑ i ∈ range (m ^ 4), |v i|) z := by rw [_root_.sum_apply]
      _ ≤ _ := (Real.le_norm_self _).trans (((∑ i ∈ range (m ^ 4), |v i|).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)))
  nlinarith only [he, mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hm)
    (show 0 < (m : ℝ)^3 by positivity)]

theorem countable_hits (T : Arrays c →L[ℝ] StrongDual ℝ Y) (z : Y) :
    {i : K | ∃ x : D.E, 0 < |T (Arrays.insert c i x)| z}.Countable := by
  let S (n : ℕ) := {i : K | ∃ x : D.E, ‖x‖ ≤ 1 ∧
    1 / ((n : ℝ) + 1) ≤ |T (Arrays.insert c i x)| z}
  have hc : (⋃ n, S n).Countable := Set.countable_iUnion fun n =>
    (finite_hits T z (show 0 < 1 / ((n : ℝ) + 1) by positivity)).countable
  apply hc.mono
  rintro i ⟨x, hx⟩
  have hne : x ≠ 0 := by
    intro he
    simp [he] at hx
  let r := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hne)
  have he (f : StrongDual ℝ Y) : |r • f| = r • |f| := by
    have hu := (OrderIso.smulRight hr).map_sup f (-f)
    rw [OrderIso.smulRight_apply, OrderIso.smulRight_apply, OrderIso.smulRight_apply,
      smul_neg] at hu
    exact hu.symm
  have hpos : 0 < |T (Arrays.insert c i (r • x))| z := by
    rw [map_smul, map_smul, he, smul_apply, smul_eq_mul]
    exact mul_pos hr hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine Set.mem_iUnion.mpr ⟨n, r • x, ?_, hn.le⟩
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact inv_mul_le_one

end BL.A3.Detection
