import Lean_Code.Preduals.Selection.Estimates
import Lean_Code.Preduals.Array.Signs

/-!
# Growth comparison for the three failure configurations

The fixed target sees the sum of identical vectors. Distinct targets
are controlled by choosing finite signs. At a single-coordinate failure,
the clique test reads the same excess in every coordinate.
-/

open Finset
open scoped Classical
namespace BL.A3.Selection

private theorem quadratic {a b d : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ)^2 * a ≤ (n : ℝ)^2 * b + (n : ℝ) * d) :
    a ≤ b := by
  by_contra! hba
  obtain ⟨m, hm⟩ := exists_nat_gt (d / (a - b))
  let n := m + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : d / (a - b) < (n : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (Nat.le_succ m))
  have hd := (div_lt_iff₀ (sub_pos.mpr hba)).mp he
  linarith only [h n hn, mul_lt_mul_of_pos_left hd hn']

private theorem fixed_growth {v C M : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) * v)^8 ≤ C^8 * ((n : ℝ)^2 * M^8 + (n : ℝ) * M^8)) : v^8 ≤ 0 := by
  apply quadratic (d := 2 * C^8 * M^8)
  intro n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hu : (n : ℝ)^3 * v^8 ≤ C^8 * ((n : ℝ)^2 * M^8 + (n : ℝ) * M^8) := by
    refine le_trans ?_ (h n hn)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' (by decide : 3 ≤ 8)) (by positivity)
  have hs : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have hv := mul_le_mul_of_nonneg_right hs (show 0 ≤ C^8 * M^8 by positivity)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu,hv]

variable {D : Coordinate} {K : Type} {c : Coloring D K}
    {Z : Family c} {R : K → K → Prop} {C : ℝ}
    {e : Bool} {h : D.H} {M a : ℝ}

private theorem no_fixed (hb : Estimates Z R C) (hM : 0 ≤ M) (ha : 0 ≤ a) :
    ¬ Fixed Z R e h M a := by
  rintro ⟨v,j,hv,hf⟩
  apply (pow_pos (norm_pos_iff.mpr hv) 8).not_ge
  apply fixed_growth (C := C) (M := M)
  intro n _
  obtain ⟨s,x,hs,hr,hx⟩ := hf n
  have hw : Allowed c s h M a M := fun _ _ _ _ _ _ _ => Or.inl le_rfl
  have hu := hb e h M a M hM ha s hr hw x (fun i hi => (hx i hi).1)
    (fun _ => 1) (by simp)
  simp only [one_smul,hs] at hu
  have he : (∑ i ∈ s, x i).val j = (n : ℝ) • v := by
    rw [Arrays.val_sum,Finset.sum_apply]
    calc
      _ = ∑ _i ∈ s, v := Finset.sum_congr rfl fun i hi => (hx i hi).2
      _ = _ := by rw [sum_const,hs,Nat.cast_smul_eq_nsmul]
  have hl := Arrays.coord_le (∑ i ∈ s, x i) j
  rw [he,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hl
  exact (pow_le_pow_left₀ (by positivity) hl 8).trans hu

private theorem no_moving (hb : Estimates Z R C) (hM : 0 ≤ M) (ha : 0 ≤ a) :
    ¬ Moving Z R e h M a := by
  rintro ⟨v,hv,hf⟩
  apply (pow_pos (norm_pos_iff.mpr hv) 8).not_ge
  apply quadratic (d := C^8 * M^8)
  intro n _
  obtain ⟨s,x,t,hs,hr,hinj,hc₁,hc₂,hx⟩ := hf n
  have hw : Allowed c s h M a 0 := by
    intro i hi j hj hij g hg
    rw [hc₁ i hi j hj hij] at hg
    contradiction
  obtain ⟨u,hu,hu'⟩ := Arrays.signs t x s
  let z := ∑ i ∈ s, u i • x i
  have hub : ‖z‖^8 ≤ C^8 * ((s.card : ℝ)^2 * 0^8 + s.card * M^8) :=
    hb e h M a 0 hM ha s hr hw x (fun i hi => (hx i hi).1) u hu
  have hcl := Arrays.clique_le z hc₂
  simp only [D.p_unit] at hcl
  rw [Finset.sum_image hinj] at hcl
  have hsum : (n : ℝ) * ‖v‖ ^ 4 ≤ ∑ i ∈ s, ‖z.val (t i)‖ ^ 4 := by
    calc
      _ = ∑ _i ∈ s, ‖v‖ ^ 4 := by rw [sum_const,nsmul_eq_mul,hs]
      _ = ∑ i ∈ s, ‖(x i).val (t i)‖ ^ 4 :=
        Finset.sum_congr rfl fun i hi => by rw [(hx i hi).2]
      _ ≤ _ := hu'
  have ht := (pow_le_pow_left₀ (by positivity) hsum 2).trans (hcl.trans hub)
  rw [mul_pow,← pow_mul,hs] at ht
  exact ht.trans_eq (by ring)

private theorem no_diagonal (hC : 0 ≤ C) (hb : Estimates Z R C) (hM : 0 ≤ M) (ha : 0 ≤ a) :
    ¬ Diagonal Z R C e h M a := by
  rintro ⟨v,hv,hf⟩
  apply hv.not_ge
  apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) (mul_nonneg hC ha)
  apply quadratic (d := C^8 * M^8)
  intro n _
  obtain ⟨s,x,hs,hr,hc,hx⟩ := hf n
  have hw : Allowed c s h M a a := by
    intro i hi j hj hij g hg
    rw [hc i hi j hj hij] at hg
    exact Or.inr ⟨(Option.some.inj hg).symm,le_rfl⟩
  have hu := hb e h M a a hM ha s hr hw x (fun i hi => (hx i hi).1)
    (fun _ => 1) (by simp)
  simp only [one_smul,hs] at hu
  let z := ∑ i ∈ s, x i
  have he (i : K) (hi : i ∈ s) : z.val i = v := by
    unfold z
    rw [Arrays.val_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
    · exact (hx i hi).2.1
    · exact fun j hj hji => (hx j hj).2.2 i hji
  have hl := (Arrays.clique_le z hc).trans hu
  have hsum : (∑ i ∈ s, D.p h (z.val i)^4) = (n : ℝ) * D.p h v ^ 4 := by
    calc
      _ = ∑ _i ∈ s, D.p h v ^ 4 := Finset.sum_congr rfl fun i hi => by rw [he i hi]
      _ = _ := by rw [sum_const,nsmul_eq_mul,hs]
  rw [hsum,mul_pow,← pow_mul] at hl
  exact hl.trans_eq (by ring)

/-- The common energy estimate rules out every configuration supplied
by the selection theorem. -/
theorem no_failure (hC : 0 ≤ C) (hb : Estimates Z R C) : ¬ Failure Z R C := by
  rintro ⟨e,h,M,a,hM,ha,hf|hf|hf⟩
  · exact no_fixed hb hM ha hf
  · exact no_moving hb hM ha hf
  · exact no_diagonal hC hb hM ha hf

end BL.A3.Selection
