import Lean_Code.CM.Obstruction.Lift

/-! The auxiliary band losses in a diagonal entry. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Probe
variable {m : ℕ} {P : Row m →L[ℝ] Row 0}

theorem ρ_union (t : FinPt) (A B : Set Off) :
    ρ P t (A ∪ B) ≤ ρ P t A + ρ P t B := by
  have he : A ∪ B = A ∪ (B \ A) := by ext; simp
  rw [he, ρ_add _ _ _ _ Set.disjoint_sdiff_right]
  apply add_le_add le_rfl
  apply ρ_le
  intro x hx h1
  apply ρ_apply_one _ _ _ _ h1
  obtain ⟨hs,ha⟩ := mem_band.mp hx
  refine mem_band.mpr ⟨hs,fun q hq u => ha q ?_ u⟩
  cases q <;> simp [inside] at hq ⊢
  exact fun h => (hq h).elim

theorem test_norm (m : ℕ) {b} (hb : Valid b) (A) : ‖test m hb A‖ ≤ 1 := by
  apply Row.order_bound (test m hb A) zero_le_one (flag_le A)
  intro q u
  rw [test_aux,abs_mul,abs_of_nonneg (wt_nn _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le _ _)).trans (bit_le _ _ _ _)

namespace Packet
variable (s : Packet P)
def changed (n : ℕ) := s.lift (Bin.e n) - test m s.hb (s.A n)

theorem scalar_changed (n) : ZeroScalar (s.changed n) :=
  fun i => by simp [changed,s.src_e]

theorem bound_changed (n) : ‖s.changed n‖ ≤ 3 := by
  refine (norm_sub_le _ _).trans ?_
  have h : ‖Bin.e n‖ ≤ 1 := Bin.χ_bound _
  linarith [s.lift_bound (Bin.e n),test_norm m s.hb (s.A n)]

def bad (n) := (s.G n \ s.R n) ∪ exceptional s.A

theorem same (n) (a : Off) (ha : a ∉ s.bad n) (u : Pt) :
    Row.aux (s.changed n) (some a) u = 0 := by
  have hq : s.ok (some a) := fun h => ha (Or.inr h)
  have he : a ∉ s.G n \ s.R n := fun h => ha (Or.inl h)
  rw [changed,Row.aux_sub,lift_aux,put,if_pos hq,s.common_e n a he,test_aux,sub_self]

theorem remainder (n) :
    ‖s.changed n - cut (s.bad n) (s.scalar_changed n)‖ ≤ wt m none * 3 := by
  have hC := mul_nonneg (wt_nn m none) (by norm_num : (0:ℝ) ≤ 3)
  apply Row.order_bound _ hC
  · intro i
    rw [Row.fst_sub,cut_fst,s.scalar_changed n i,sub_zero,abs_zero]
    exact hC
  · rintro (_|a) u
    · rw [Row.aux_sub,cut_aux,if_neg (by simp [inside]),sub_zero,changed,
        Row.aux_sub,lift_aux,test_aux,← mul_sub,abs_mul,abs_of_nonneg (wt_nn _ _)]
      apply mul_le_mul_of_nonneg_left _ (wt_nn _ _)
      refine (abs_sub ..).trans ?_
      have h : ‖Bin.e n‖ ≤ 1 := Bin.χ_bound _
      linarith [s.put_bound (Bin.e n) none u,bit_le s.b (s.A n) none u]
    · rw [Row.aux_sub,cut_aux]
      by_cases ha : a ∈ s.bad n
      · rw [if_pos (show inside (s.bad n) (some a) from ha),sub_self,abs_zero]; exact hC
      · rw [s.same _ _ ha,ite_self,sub_self,abs_zero]; exact hC

theorem difference (n) :
    |ν P (s.t n) (s.changed n)| ≤ 6 * η + 6 * ‖P‖ / ((m:ℝ)+1) := by
  let z := cut (s.bad n) (s.scalar_changed n)
  have hρ : ρ P (s.t n) (s.bad n) ≤ 2*η := by
    refine (ρ_union _ _ _).trans ?_
    linarith [s.small n,s.cheap n]
  have h1 : |ν P (s.t n) z| ≤ 6 * η := by
    apply (ρ_apply _ _ _ (cut_mem _ (s.scalar_changed n))).trans
    have hz : ‖z‖ ≤ 3 := (cut_norm _ _).trans (s.bound_changed n)
    exact (mul_le_mul hρ hz (norm_nonneg _) (mul_nonneg (by norm_num) η_pos.le)).trans
      (le_of_eq (by ring))
  have h2 : |ν P (s.t n) (s.changed n-z)| ≤ 6 * ‖P‖ / ((m:ℝ)+1) := by
    rw [← Real.norm_eq_abs]
    refine ((ν P (s.t n)).le_opNorm _).trans ?_
    refine (mul_le_mul (ν_norm P (s.t n)) (s.remainder n) (norm_nonneg _) (by positivity)).trans ?_
    rw [wt_none,div_eq_mul_inv]
    exact le_of_eq (by ring)
  rw [map_sub] at h2
  have h3 := abs_sub_le (ν P (s.t n) (s.changed n)) (ν P (s.t n) z) 0
  rw [sub_zero,sub_zero] at h3
  linarith

end Packet
end BL.CM.Probe
