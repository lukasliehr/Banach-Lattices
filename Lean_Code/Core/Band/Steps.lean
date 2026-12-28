import Lean_Code.Core.Band.Principal

/-!
# Step approximation by band projections

Cut at the levels k/n of the dominating vector. The differences of
successive cuts are disjoint projections summing to the identity.
-/

open Finset
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

@[simp] theorem principalProj_zero (hc : IsDedekindComplete X) (x : X) :
    principalProj hc 0 x = 0 := principalProj_kill hc (DisjointVec.zero_right _)

/-- The finite partition and both order estimates for its lower step
approximation. The index set is `Finset.range n`. -/
theorem bandSteps (hc : IsDedekindComplete X) {u w : X} (hu : 0 ≤ u) (huw : u ≤ w)
    (n : ℕ) (hn : 0 < n) :
    ∃ Q : ℕ → X →L[ℝ] X,
      (∀ k, IsBandProjection (Q k)) ∧
      (∀ k l, k ≠ l → ∀ x, Q k (Q l x) = 0) ∧
      (∀ x, ∑ k ∈ range n, Q k x = x) ∧
      (∀ k : ℕ, ((k : ℝ) / n) • Q k w ≤ Q k u ∧
        Q k u ≤ (((k : ℝ) + 1) / n) • Q k w) ∧
      0 ≤ u - ∑ k ∈ range n, ((k : ℝ) / n) • Q k w ∧
      u - ∑ k ∈ range n, ((k : ℝ) / n) • Q k w ≤ (n : ℝ)⁻¹ • w := by
  let r (k : ℕ) := (k : ℝ) / n
  let d (k : ℕ) := u - r k • w
  let P (k : ℕ) := if k = 0 then ContinuousLinearMap.id ℝ X else principalProj hc (d k)⁺
  have hp (k) : IsBandProjection (P k) := by
    unfold P
    split
    · exact IsBandProjection.id
    · exact principalProj_is _ _
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpn (x : X) : P n x = 0 := by
    rw [show P n = principalProj hc (d n)⁺ from if_neg hn.ne']
    have he : d n = u - w := by
      unfold d r
      rw [div_self hn'.ne', one_smul]
    rw [he, posPart_of_nonpos (sub_nonpos.mpr huw), principalProj_zero]
  have hnest {k l : ℕ} (h : k ≤ l) (x : X) : P k (P l x) = P l x := by
    by_cases hk : k = 0
    · simp [P, hk]
    have hl : l ≠ 0 := by omega
    simp only [P, if_neg hk, if_neg hl]
    apply principalProj_nested_pos hc (posPart_nonneg _)
    apply posPart_mono
    exact sub_le_sub_left (smul_le_smul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn'.le) (hu.trans huw)) _
  let Q (k : ℕ) := P k - P (k+1)
  have hQ (k : ℕ) : IsBandProjection (Q k) :=
    (hp k).sub (hp (k+1)) (hnest (Nat.le_succ k))
  have hd {k l : ℕ} (h : k < l) (x : X) : Q k (Q l x) = 0 := by
    simp only [Q, sub_apply, map_sub, hnest h.le, hnest (Nat.le_succ_of_le h.le),
      hnest (show k + 1 ≤ l from h), hnest (Nat.succ_le_succ h.le), sub_self]
  have hj (k l : ℕ) (h : k ≠ l) (x : X) : Q k (Q l x) = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hd h x
    · rw [(hQ k).commute (hQ l), hd h]
  have hsum (x : X) : ∑ k ∈ range n, Q k x = x := by
    change ∑ k ∈ range n, (P k x - P (k + 1) x) = x
    rw [sum_range_sub' (fun k => P k x), hpn, sub_zero]
    simp [P]
  have hstep (k : ℕ) : r k • Q k w ≤ Q k u ∧ Q k u ≤ r (k+1) • Q k w := by
    constructor
    · have hpos : 0 ≤ P k (d k) := by
        by_cases hk : k = 0
        · simpa [hk, P, d, r] using hu
        · simpa only [P, if_neg hk, principalProj_posPart] using posPart_nonneg (d k)
      have he : P k (Q k (d k)) = Q k (d k) := by
        simp only [Q, sub_apply, map_sub, (hp k).idem, hnest (Nat.le_succ k)]
      have h := (hQ k).pos hpos
      rw [(hQ k).commute (hp k), he, show d k = u - r k • w from rfl, map_sub, map_smul] at h
      exact sub_nonneg.mp h
    · have hneg : d (k+1) - P (k+1) (d (k+1)) ≤ 0 := by
        rw [sub_nonpos]
        simp only [P, if_neg (Nat.succ_ne_zero k), principalProj_posPart]
        exact le_posPart _
      have h := (hp k).mono hneg
      rw [map_zero, map_sub, hnest (Nat.le_succ k)] at h
      change Q k (d (k + 1)) ≤ 0 at h
      rw [show d (k + 1) = u - r (k+1) • w from rfl, map_sub, map_smul] at h
      exact sub_nonpos.mp h
  refine ⟨Q, hQ, hj, hsum, ?_, ?_, ?_⟩
  · intro k
    simpa only [r, Nat.cast_add, Nat.cast_one] using hstep k
  · exact sub_nonneg.mpr ((sum_le_sum (s := range n)
      (fun k _ => (hstep k).1)).trans_eq (hsum u))
  · have he : ∑ k ∈ range n, (n : ℝ)⁻¹ • Q k w = (n : ℝ)⁻¹ • w := by
      rw [← Finset.smul_sum, hsum]
    rw [sub_le_iff_le_add']
    calc
      u = ∑ k ∈ range n, Q k u := (hsum u).symm
      _ ≤ ∑ k ∈ range n, r (k+1) • Q k w :=
        sum_le_sum (fun k _ => (hstep k).2)
      _ = _ := by
        rw [← he, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        rw [← add_smul]
        congr 1
        simp [r, add_div, one_div]

/-- A closed linear subspace invariant under every band projection is an
ideal. The positive interval is approximated by finite step vectors. -/
theorem ideal_of_invariant (hc : IsDedekindComplete X) {S : Submodule ℝ X}
    (hs : IsClosed (S : Set X))
    (hi : ∀ P : X →L[ℝ] X, IsBandProjection P → ∀ x ∈ S, P x ∈ S) :
    IsLatticeIdeal S := by
  have ha (x : X) (hx : x ∈ S) : |x| ∈ S := by
    have hu := hi _ (principalProj_is hc x⁺) x hx
    have hv := hi _ (principalProj_is hc x⁻) x hx
    rw [principalProj_posPart] at hu
    rw [principalProj_negPart] at hv
    rw [← posPart_add_negPart]
    exact S.add_mem hu (S.neg_mem_iff.mp hv)
  have hinterval (u w : X) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ∈ S) : u ∈ S := by
    refine hs.closure_subset (Metric.mem_closure_iff.mpr ?_)
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖w‖ / ε)
    have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    obtain ⟨Q, hQ, _, _, _, h₁, h₂⟩ := bandSteps hc hu huw n (Nat.cast_pos.mp hn')
    refine ⟨∑ k ∈ range n, ((k : ℝ) / n) • Q k w,
      S.sum_mem (fun k _ => S.smul_mem _ (hi _ (hQ k) w hw)), ?_⟩
    rw [dist_eq_norm]
    have hb := norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg h₁).le.trans (h₂.trans (le_abs_self _)))
    apply hb.trans_lt
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), inv_mul_lt_iff₀ hn']
    exact (div_lt_iff₀ hε).mp hn
  intro x y hy hxy
  have hx : x⁺ ≤ |y| := (sup_le (le_abs_self x) (abs_nonneg _)).trans hxy
  have hz : x⁻ ≤ |y| := (sup_le (neg_le_abs x) (abs_nonneg _)).trans hxy
  rw [← posPart_sub_negPart x]
  exact S.sub_mem (hinterval _ _ (posPart_nonneg x) hx (ha _ hy))
    (hinterval _ _ (negPart_nonneg x) hz (ha _ hy))

end BL
