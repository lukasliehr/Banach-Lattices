import Lean_Code.AM.Directions.Basic

/-!
# Five directions and even profiles

The first harmonic on the finite group is a projection. Translating an
arbitrary even function rotates its projected vector by the same angle.
The five sampled directions give at least three values under every
nonzero linear functional.
-/

noncomputable section

namespace BL.Q5

private theorem turn_sum (f : G → ℝ) : ∑ r, f (r + 4) = ∑ r, f r :=
  Equiv.sum_comp (Equiv.addRight (4 : G)) f

private theorem moments :
    (∑ r, u r 0 * u r 0) = 8 ∧ (∑ r, u r 1 * u r 1) = 8 ∧
    (∑ r, u r 0 * u r 1) = 0 ∧ (∑ r, u r 1 * u r 0) = 0 := by
  have he := turn_sum (fun r => u r 0 * u r 0)
  simp only [u_turn_zero, neg_mul_neg] at he
  have hm := turn_sum (fun r => u r 0 * u r 1)
  simp only [u_turn_zero, u_turn_one, neg_mul, Finset.sum_neg_distrib] at hm
  have hm' : (∑ r, u r 0 * u r 1) = ∑ r, u r 1 * u r 0 :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hs : ∑ r, (u r 0 ^ 2 + u r 1 ^ 2) = 16 := by
    simp only [u_sq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, G, ZMod.card]
    norm_num
  rw [Finset.sum_add_distrib] at hs
  simp only [sq] at hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem B_J (x : V) : B (J x) = x := by
  have he (i : Fin 2) : B (J x) i =
      (x 0 * ∑ r, u r 0 * u r i) / 8 + (x 1 * ∑ r, u r 1 * u r i) / 8 := by
    simp only [B_apply, J_apply, dotProduct, Fin.sum_univ_two, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, add_div]
  obtain ⟨h0, h1, h01, h10⟩ := moments
  ext i
  rw [he]
  fin_cases i
  · change (x 0 * ∑ r, u r 0 * u r 0) / 8 + (x 1 * ∑ r, u r 1 * u r 0) / 8 = x 0
    rw [h0, h10]
    ring
  · change (x 0 * ∑ r, u r 0 * u r 1) / 8 + (x 1 * ∑ r, u r 1 * u r 1) / 8 = x 1
    rw [h01, h1]
    ring

theorem B_one : B 1 = 0 := by
  have h0 := turn_sum (fun r => u r 0)
  have h1 := turn_sum (fun r => u r 1)
  simp only [u_turn_zero, u_turn_one, Finset.sum_neg_distrib] at h0 h1
  have hs (i : Fin 2) : (∑ r, u r i) = 0 := by
    fin_cases i
    · change (∑ r, u r 0) = 0
      linarith
    · change (∑ r, u r 1) = 0
      linarith
  ext i
  simp only [B_apply, Pi.one_apply, one_mul, hs, zero_div, Pi.zero_apply]

/-- Every sample is the same even function shifted by the color. -/
theorem J_v : ∃ h : G → ℝ, (∀ r, h (-r) = h r) ∧
    ∀ s r, J (v s) r = h (r - (s.val : G)) := by
  refine ⟨fun r => u r 0, u_neg_zero, ?_⟩
  intro s r
  dsimp only
  rw [J_apply, dotProduct, Fin.sum_univ_two, v, sub_eq_add_neg, u_add_zero, u_neg_zero, u_neg_one]
  ring

private theorem even_sine_sum (f : G → ℝ) (hf : ∀ r, f (-r) = f r) :
    (∑ r, f r * u r 1) = 0 := by
  have h : (∑ r, f (-r) * u (-r) 1) = ∑ r, f r * u r 1 :=
    Equiv.sum_comp (Equiv.neg G) (fun r => f r * u r 1)
  simp only [hf, u_neg_one, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-- B maps all translates of an even profile to the same scalar multiple
of the corresponding direction. -/
theorem B_even (f : G → ℝ) (hf : ∀ r, f (-r) = f r) :
    ∃ c : ℝ, ∀ s : S, B (fun r => f (r - (s.val : G))) = c • v s := by
  have hz := even_sine_sum f hf
  refine ⟨(∑ r, f r * u r 0) / 8, fun s => ?_⟩
  let t : G := s.val
  have hs (i : Fin 2) : B (fun r => f (r-t)) i = (∑ r, f r * u (r+t) i) / 8 := by
    rw [B_apply, ← Equiv.sum_comp (Equiv.addRight t) (fun r => f (r-t) * u r i)]
    simp
  ext i
  rw [hs, Pi.smul_apply, smul_eq_mul, v]
  change (∑ r, f r * u (r+t) i) / 8 = (∑ r, f r * u r 0) / 8 * u t i
  fin_cases i
  · change (∑ r, f r * u (r+t) 0) / 8 = (∑ r, f r * u r 0) / 8 * u t 0
    simp only [u_add_zero, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hz]
    ring
  · change (∑ r, f r * u (r+t) 1) / 8 = (∑ r, f r * u r 0) / 8 * u t 1
    simp only [u_add_one, mul_add, ← mul_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, hz]
    ring

/-- In coordinates along a fixed vector and its quarter turn, the image of
the unit circle is again a circle. -/
private def perp (z : V) (s : S) : ℝ := z 0 * v s 1 - z 1 * v s 0

private theorem squares (z : V) (s : S) :
    (z ⬝ᵥ v s)^2 + (perp z s)^2 = (z 0)^2 + (z 1)^2 := by
  have h : (v s 0)^2 + (v s 1)^2 = 1 := u_sq _
  rw [dotProduct, Fin.sum_univ_two, perp]
  linear_combination ((z 0)^2 + (z 1)^2) * h

private theorem same_point {z : V} (hz : z ≠ 0) {i j : S} (ha : z ⬝ᵥ v i = z ⬝ᵥ v j)
    (hb : perp z i = perp z j) : i = j := by
  have hp : (z 0)^2 + (z 1)^2 ≠ 0 := by
    intro h
    apply hz
    ext k
    fin_cases k
    · change z 0 = 0
      nlinarith [sq_nonneg (z 1)]
    · change z 1 = 0
      nlinarith [sq_nonneg (z 0)]
  simp only [dotProduct, Fin.sum_univ_two] at ha
  unfold perp at hb
  apply v_injective
  ext k
  apply mul_left_cancel₀ hp
  fin_cases k
  · change ((z 0)^2 + (z 1)^2) * v i 0 = ((z 0)^2 + (z 1)^2) * v j 0
    linear_combination z 0 * ha - z 1 * hb
  · change ((z 0)^2 + (z 1)^2) * v i 1 = ((z 0)^2 + (z 1)^2) * v j 1
    linear_combination z 1 * ha + z 0 * hb

private theorem fiber {z : V} (hz : z ≠ 0) (i : S) :
    ∃ j : S, ∀ k : S, z ⬝ᵥ v i = z ⬝ᵥ v k → k = i ∨ k = j := by
  have two (k : S) (h : z ⬝ᵥ v i = z ⬝ᵥ v k) (hne : k ≠ i) :
      perp z k = -perp z i := by
    have hs : perp z k ^ 2 = perp z i ^ 2 := by
      have hi := squares z i
      rw [h] at hi
      linarith [squares z k]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left (fun e => hne (same_point hz h.symm e))
  by_cases h : ∃ j : S, z ⬝ᵥ v i = z ⬝ᵥ v j ∧ j ≠ i
  · obtain ⟨j, hj, hj'⟩ := h
    refine ⟨j, fun k hk => or_iff_not_imp_left.mpr fun hne => ?_⟩
    exact same_point hz (hk.symm.trans hj) ((two k hk hne).trans (two j hj hj').symm)
  · exact ⟨i, fun k hk => Or.inl (by by_contra hne; exact h ⟨k, hk, hne⟩)⟩

private theorem outside_four (i j k l : S) : ∃ m : S, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  have h : ({i,j,k,l} : Finset S).card < (Finset.univ : Finset S).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h₁ := Finset.card_insert_le i ({j,k,l} : Finset S)
    have h₂ := Finset.card_insert_le j ({k,l} : Finset S)
    have h₃ := Finset.card_insert_le k ({l} : Finset S)
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨m, by simpa using hm⟩

/-- A nonzero linear functional takes at least three distinct values on
the five selected directions. -/
theorem three_values (z : V) (hz : z ≠ 0) :
    ∃ i j k : S, z ⬝ᵥ v i ≠ z ⬝ᵥ v j ∧ z ⬝ᵥ v i ≠ z ⬝ᵥ v k ∧ z ⬝ᵥ v j ≠ z ⬝ᵥ v k := by
  obtain ⟨i', hi⟩ := fiber hz 0
  obtain ⟨j, hj0, hj', _, _⟩ := outside_four 0 i' 0 i'
  obtain ⟨j', hj⟩ := fiber hz j
  obtain ⟨k, hk0, hki, hkj, hkj'⟩ := outside_four 0 i' j j'
  exact ⟨0, j, k, fun e => (hi _ e).elim hj0 hj', fun e => (hi _ e).elim hk0 hki,
    fun e => (hj _ e).elim hkj hkj'⟩

end BL.Q5
