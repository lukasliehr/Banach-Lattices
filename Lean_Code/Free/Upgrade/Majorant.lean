import Mathlib

/-!
# A positive majorant for interval tests

Separating a cone in the product with the scalar line suffices to
dominate the absolute value of a functional on all order intervals.
-/

namespace BL.F1.Upgrade

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

omit [IsOrderedAddMonoid X] in
theorem abs_smul_le (c : ℝ) (x : X) : |c • x| ≤ |c| • |x| := by
  have aux (a : ℝ) (ha : 0 ≤ a) : |a • x| ≤ a • |x| := by
    rw [abs_le', ← smul_neg]
    exact ⟨smul_le_smul_of_nonneg_left (le_abs_self x) ha,
      smul_le_smul_of_nonneg_left (neg_le_abs x) ha⟩
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    exact aux c h
  · rw [abs_of_nonpos h]
    simpa only [neg_smul, abs_neg] using aux (-c) (neg_nonneg.mpr h)

variable [HasSolidNorm X]

/-- A single continuous functional controls every order interval. -/
theorem majorant (f : X →L[ℝ] ℝ) :
    ∃ g : X →L[ℝ] ℝ, ∀ x y : X, |y| ≤ x → |f y| ≤ g x := by
  let C := {p : X × ℝ | ∃ y : X, |y| ≤ p.1 ∧ f y = p.2}
  have sm {p : X × ℝ} (hp : p ∈ C) {a : ℝ} (ha : 0 ≤ a) : a • p ∈ C := by
    obtain ⟨y, hy, he⟩ := hp
    refine ⟨a • y, ?_, ?_⟩
    · exact (abs_smul_le a y).trans (by
        rw [abs_of_nonneg ha]
        exact smul_le_smul_of_nonneg_left hy ha)
    · rw [map_smul, he]
      rfl
  have add {p q : X × ℝ} (hp : p ∈ C) (hq : q ∈ C) : p + q ∈ C := by
    obtain ⟨y, hy, he⟩ := hp
    obtain ⟨z, hz, he'⟩ := hq
    refine ⟨y + z, (abs_add_le y z).trans (add_le_add hy hz), ?_⟩
    rw [map_add, he, he']
    rfl
  have hconv : Convex ℝ C := fun _ hp _ hq _ _ ha hb _ => add (sm hp ha) (sm hq hb)
  have hc : closure C ⊆ {p : X × ℝ | p.2 ≤ ‖f‖ * ‖p.1‖} := by
    apply closure_minimal _ (isClosed_le continuous_snd (continuous_const.mul continuous_fst.norm))
    rintro p ⟨y, hy, he⟩
    have hu := f.le_opNorm y
    rw [Real.norm_eq_abs] at hu
    exact he.ge.trans ((le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_left
      (norm_le_norm_of_abs_le_abs (hy.trans (le_abs_self _))) (norm_nonneg _))))
  let v : X × ℝ := (0, 1)
  have hv : v ∉ closure C := by
    intro h
    have h' : (1 : ℝ) ≤ ‖f‖ * ‖(0 : X)‖ := hc h
    norm_num at h'
  obtain ⟨l, r, hlt, hgt⟩ :=
    geometric_hahn_banach_point_closed hconv.closure isClosed_closure hv
  have hz : (0 : X × ℝ) ∈ C := ⟨0, by simp, by simp⟩
  have hr : r < 0 := by simpa using hgt _ (subset_closure hz)
  have hn : 0 < -l v := neg_pos.mpr (hlt.trans hr)
  have hl (p : X × ℝ) (hp : p ∈ C) : 0 ≤ l p := by
    by_contra! h
    have hs := sm hp (div_nonneg_of_nonpos hr.le h.le)
    have h' := hgt _ (subset_closure hs)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne] at h'
    exact lt_irrefl _ h'
  let g : X →L[ℝ] ℝ := (-l v)⁻¹ • (l.comp (ContinuousLinearMap.inl ℝ X ℝ))
  have aux (x y : X) (h : |y| ≤ x) : f y ≤ g x := by
    have h' := hl (x, f y) ⟨y, h, rfl⟩
    have he : (x, f y) = (x, 0) + f y • v := by ext <;> simp [v]
    rw [he, map_add, map_smul, smul_eq_mul] at h'
    change f y ≤ (-l v)⁻¹ * l (x, 0)
    rw [le_inv_mul_iff₀ hn]
    linarith
  refine ⟨g, fun x y h => abs_le'.mpr ⟨aux x y h, ?_⟩⟩
  simpa only [map_neg] using aux x (-y) (by rwa [abs_neg])

end BL.F1.Upgrade
