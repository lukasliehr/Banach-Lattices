import Lean_Code.AM.Selection.Records

/-! # The cardinal bounds for the well-ordered construction -/

open Cardinal Set
noncomputable section

namespace BL.Q5.Select

abbrev Rank := (#Branch).ord.ToType

theorem branch_card : #Branch = 𝔠 := by
  rw [Branch, mk_arrow, lift_id, lift_id, mk_bool, mk_nat]
  rfl

theorem test_card : #Test ≤ 𝔠 := by
  let code (t : Test) : (ℕ → Row) × (ℕ → ℕ → ℝ) × ℝ × ℝ :=
    (t.a, t.b, t.M, t.δ)
  have hc : Function.Injective code := by
    rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ h
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  have hv : #V = 𝔠 := by
    rw [mk_congr (finTwoArrowEquiv ℝ), mk_prod, mk_real, lift_id, continuum_mul_self]
  refine (mk_le_of_injective hc).trans_eq ?_
  simp only [Row, mk_prod, mk_arrow, lift_id, hv, mk_real, mk_nat,
    continuum_power_aleph0, continuum_mul_self]

theorem schedule : ∃ t : Rank → Test, Function.Surjective t := by
  have h : #Test ≤ #Rank := by
    rw [mk_ord_toType, branch_card]
    exact test_card
  obtain ⟨e⟩ := h
  exact ⟨_, Function.invFun_surjective e.injective⟩

theorem naming : Nonempty (Branch ≃ Rank) :=
  Cardinal.eq.mp (mk_ord_toType _).symm

/-- At each step fewer than continuum many points have been excluded.
All exceptional sets have the same countable upper bound, so the argument
also applies if the continuum is singular. -/
theorem fresh (i : Rank) (history : Iio i → Entry) :
    ∃ ξ : Branch, ∀ j, ξ ≠ (history j).label ∧ ξ ∉ (history j).bad := by
  let banned (j : Iio i) := insert (history j).label (history j).bad
  have hcount (j) : (banned j).Countable := (history j).count.insert _
  have hrank : #Rank = #Branch := mk_ord_toType _
  have hi : #(Iio i) < #Branch := by
    have htype : (#Rank).ord = Ordinal.type (α := Rank) (· < ·) := by
      rw [hrank]
      exact (Ordinal.type_toType _).symm
    exact (mk_Iio_lt i htype).trans_eq hrank
  let c := max ℵ₀ #(Iio i)
  have hsmall : #(⋃ j, banned j) ≤ c := by
    refine (mk_iUnion_le banned).trans
      ((mul_le_mul' (le_max_right _ _) ?_).trans_eq (Cardinal.mul_eq_self (le_max_left _ _)))
    exact ciSup_le' fun j =>
      (le_aleph0_iff_set_countable.mpr (hcount j)).trans (le_max_left _ _)
  have hlt : c < #Branch := max_lt (aleph0_lt_continuum.trans_eq branch_card.symm) hi
  obtain ⟨ξ, hξ⟩ := compl_nonempty_of_mk_lt_mk (hsmall.trans_lt hlt)
  refine ⟨ξ, fun j => ?_⟩
  have h : ξ ∉ banned j := fun hj => hξ (mem_iUnion.mpr ⟨j,hj⟩)
  exact ⟨fun he => h (Or.inl he), fun he => h (Or.inr he)⟩

end BL.Q5.Select
