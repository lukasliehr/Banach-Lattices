import Lean_Code.Dyadic.Weak.Probe

/-! # Near-orthogonal finite sums of probes at the prescribed sizes -/

open Filter Topology MeasureTheory Finset
open scoped BL ENNReal RealInnerProductSpace
noncomputable section
namespace BL.Q3.Weak
open BL.Q8 BL.Q8.Spec BL.Q8.Spec.Space

def Near (g : ℕ → Probe) (i j : ℕ) :=
  ⟪vector (toOne 2) (g i), vector (toOne 2) (g j)⟫ ≤ (1/2:ℝ)^i

theorem near_eventually {g : ℕ → Probe} (hg : StarNull g) (i : ℕ) :
    ∀ᶠ j in atTop, Near g i j := by
  let z := vector (toOne 2) (g i)
  filter_upwards [(hg (toOne 2 z)).eventually_lt_const
    (by positivity : 0 < (1/2:ℝ)^i)] with j hj
  rw [Near,real_inner_comm,← read_vector]
  exact hj.le

private lemma finite_geometric (s : Finset ℕ) : ∑ i ∈ s, (1/2 : ℝ)^i ≤ 2 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).sum_le_tsum s (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at h
  linarith

theorem vector_sum {g : ℕ → Probe} (hg : ∀ i, ‖g i‖ ≤ 2)
    (s : Finset ℕ) (hnear : ∀ i ∈ s, ∀ j ∈ s, i < j → Near g i j) :
    ‖∑ i ∈ s, vector (toOne 2) (g i)‖ ≤ 3 * Real.sqrt (s.card : ℝ) := by
  let v (i : ℕ) := vector (toOne 2) (g i)
  have he (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      ⟪v i,v j⟫ ≤ (1/2:ℝ)^i + (1/2:ℝ)^j + if i=j then 4 else 0 := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hnear i hi j hj hij).trans (by
        rw [if_neg hij.ne,add_zero]
        exact le_add_of_nonneg_right (by positivity))
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq]
      have h : ‖v i‖ ≤ 2 := (vector_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (toOne_contraction _)).trans (hg i))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (by norm_num)
    · rw [real_inner_comm]
      exact (hnear j hj i hi hij).trans (by
        rw [if_neg hij.ne',add_zero]
        exact le_add_of_nonneg_left (by positivity))
  change ‖∑ i ∈ s, v i‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _), sum_inner]
  calc
    _ ≤ ∑ i ∈ s, (s.card * (1/2:ℝ)^i + 2 + 4) := by
      refine sum_le_sum fun i hi => ?_
      rw [inner_sum]
      refine (sum_le_sum (he i hi)).trans ?_
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hi]
      exact add_le_add (add_le_add le_rfl (finite_geometric _)) le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (finite_geometric s) (Nat.cast_nonneg (α := ℝ) s.card)]

theorem square_bound {g : ℕ → Probe} (hg : ∀ i, ‖g i‖ ≤ 2)
    (s : Finset ℕ) (hnear : ∀ i ∈ s, ∀ j ∈ s, i < j → Near g i j) (y : SquareSpace) :
    (∑ i ∈ s, g i) (toOne 2 y) ≤ 3 * Real.sqrt s.card * ‖y‖ := by
  rw [_root_.sum_apply]
  simp_rw [read_vector (toOne 2)]
  rw [← sum_inner]
  exact (real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (vector_sum hg s hnear) (norm_nonneg _))


variable {P : Spec} {H M : ℕ → ℝ}

/-- The large part is controlled by the prescribed tail estimate. The bounded
part costs at most three times the square root of the number of probes. -/
theorem dual_unit (h : P.SquareBound) (hH : ∀ k, 0 < H k) (hM : ∀ k, 0 < M k)
    (htail : StageTail h H M) (k : ℕ) {g : ℕ → Probe} (hg : ∀ i, ‖g i‖ ≤ 2)
    (s : Finset ℕ) (hnear : ∀ i ∈ s, ∀ j ∈ s, i < j → Near g i j)
    (hsize : (M k * H k)^2 ≤ (s.card : ℝ)) (x : P.Space) (hx : ‖x‖ ≤ 1) :
    (∑ i ∈ s, g i) x.val ≤ 7 * s.card / H k := by
  obtain ⟨y,hy,_,_,ht⟩ := clip h hM htail k x hx
  let G := ∑ i ∈ s, g i
  have hG : ‖G‖ ≤ s.card * (2:ℝ) :=
    (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => (2:ℝ)) (fun i _ => hg i)).trans_eq
      (by simp))
  have htail' : G (x-embed h y).val ≤ s.card * 2 * (2 / H k) :=
    (Real.le_norm_self _).trans ((G.le_of_opNorm_le hG _).trans
      (mul_le_mul_of_nonneg_left ht (by positivity)))
  rw [val_sub,embed_val,map_sub] at htail'
  have hl : G (toOne 2 y) ≤ 3 * s.card / H k := by
    refine (square_bound hg s hnear y).trans ?_
    have hs : M k * H k ≤ Real.sqrt s.card := Real.le_sqrt_of_sq_le hsize
    rw [le_div_iff₀ (hH k), mul_assoc, mul_assoc]
    have h₁ := (mul_le_mul_of_nonneg_right hy (hH k).le).trans hs
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (s.card : ℝ))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h₂
    exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  change G x.val ≤ _
  calc
    _ ≤ 3 * s.card / H k + s.card * 2 * (2 / H k) := by linarith
    _ = _ := by ring

theorem dualBound (h : P.SquareBound) (hH : ∀ k, 0 < H k) (hM : ∀ k, 0 < M k)
    (htail : StageTail h H M) (k : ℕ) {g : ℕ → Probe} (hg : ∀ i, ‖g i‖ ≤ 2)
    (s : Finset ℕ) (hnear : ∀ i ∈ s, ∀ j ∈ s, i < j → Near g i j)
    (hsize : (M k * H k)^2 ≤ (s.card : ℝ)) (x : P.Space) :
    (∑ i ∈ s, g i) x.val ≤ 7 * s.card / H k * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  have hu := dual_unit h hH hM htail k hg s hnear hsize _ hnorm
  rw [val_smul,map_smul,smul_eq_mul,inv_mul_le_iff₀ hp,mul_comm ‖x‖] at hu
  exact hu

end BL.Q3.Weak
end
