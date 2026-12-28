import Lean_Code.Free.Upgrade.Majorant

/-! # Simultaneous splitting of a positive functional on a finite list -/

namespace BL.F1
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- A functional dominated on the whole space by f ∘ abs, with prescribed
value f |x| at one point. -/
theorem signed_dual (f : X →L[ℝ] ℝ) (hf : Monotone f) (x : X) :
    ∃ h : X →L[ℝ] ℝ, h x = f |x| ∧ ∀ z, |h z| ≤ f |z| := by
  let p : Seminorm ℝ X := Seminorm.ofSMulLE (𝕜 := ℝ) (fun z => f |z|)
    (by simp) (fun a b => (hf (abs_add_le a b)).trans_eq (map_add f _ _))
    (fun c z => (hf (Upgrade.abs_smul_le _ _)).trans_eq (by
      rw [map_smul, smul_eq_mul, Real.norm_eq_abs]))
  have hp (z : X) : p z = f |z| := rfl
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp, fun z => by simpa using hf (abs_nonneg z)⟩
  let S := Submodule.span ℝ ({x} : Set X)
  let c : S →ₗ[ℝ] ℝ := (LinearEquiv.coord ℝ X x hx).toLinearMap
  let g := c.smulRight (p x)
  have bound (z : S) : g z ≤ p z.val := by
    have he : c z • x = z.val := LinearEquiv.coord_apply_smul ℝ X x hx z
    rw [← he, map_smul_eq_mul]
    change c z * p x ≤ ‖c z‖ * p x
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg p _)
  obtain ⟨l,hl,hl'⟩ := Module.Dual.exists_extension_of_le_seminorm_real S g bound
  have hc (z : X) : ‖l z‖ ≤ ‖f‖ * ‖z‖ := by
    rw [Real.norm_eq_abs]
    apply (hl' z).trans
    rw [hp]
    simpa only [Real.norm_eq_abs, norm_abs_eq_norm] using
      (le_abs_self (f |z|)).trans (show |f (|z|)| ≤ ‖f‖ * ‖|z|‖ by
        simpa [Real.norm_eq_abs] using f.le_opNorm |z|)
  refine ⟨l.mkContinuous _ hc, ?_, hl'⟩
  let x' : S := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  change l x'.val = p x
  rw [hl]
  change c x' * p x = p x
  rw [show c x' = 1 from LinearEquiv.coord_self ℝ X x hx, one_mul]

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
theorem abs_f_le (f : X →L[ℝ] ℝ) (hf : Monotone f) (x : X) : |f x| ≤ f |x| :=
  abs_le'.mpr ⟨hf (le_abs_self _), by simpa only [map_neg] using hf (neg_le_abs x)⟩

theorem split_at (f : X →L[ℝ] ℝ) (hf : Monotone f) (x : X) :
    ∃ a b : X →L[ℝ] ℝ, a + b = f ∧ Monotone a ∧ Monotone b ∧
      a |x| = |a x| ∧ b |x| = |b x| := by
  obtain ⟨h,hh,hb⟩ := signed_dual f hf x
  let a := (1/2 : ℝ) • (f + h)
  let b := (1/2 : ℝ) • (f - h)
  have ha (z : X) : a z = (f z + h z)/2 := by simp [a]; ring
  have he (z : X) : b z = (f z - h z)/2 := by simp [b]; ring
  have hab (z : X) : a z + b z = f z := by rw [ha, he]; ring
  have hpos (z : X) (hz : 0 ≤ z) : 0 ≤ a z ∧ 0 ≤ b z := by
    have ht := abs_le.mp (hb z)
    rw [abs_of_nonneg hz] at ht
    rw [ha, he]
    constructor <;> linarith
  have h₁ : Monotone a := fun y z hy => by
    simpa using (hpos _ (sub_nonneg.mpr hy)).1
  have h₂ : Monotone b := fun y z hy => by
    simpa using (hpos _ (sub_nonneg.mpr hy)).2
  have h₃ := abs_f_le a h₁ x
  have h₄ := abs_f_le b h₂ x
  refine ⟨a,b,ContinuousLinearMap.ext hab,h₁,h₂, ?_, ?_⟩ <;>
    linarith [hab |x|, ha x, he x, le_abs_self (a x), neg_le_abs (b x)]


omit [HasSolidNorm X] [PosSMulMono ℝ X] [IsOrderedAddMonoid X] in
private theorem saturated {a b : X →L[ℝ] ℝ} (ha : Monotone a) (hb : Monotone b)
    {x : X} (h : (a+b) |x| = |(a+b) x|) :
    a |x| = |a x| ∧ b |x| = |b x| := by
  simp only [add_apply] at h
  have h₁ := abs_f_le a ha x
  have h₂ := abs_f_le b hb x
  constructor <;> linarith [abs_add_le (a x) (b x)]

/-- Repeated binary splitting. Every previously resolved modulus remains
resolved on each positive piece of a subsequent splitting. -/
theorem splitPositive (f : X →L[ℝ] ℝ) (hf : Monotone f) (xs : List X) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → X →L[ℝ] ℝ),
      (∀ i, Monotone (g i)) ∧ (∀ z, ∑ i, g i z = f z) ∧
        ∀ i, ∀ x ∈ xs, g i |x| = |g i x| := by
  induction xs with
  | nil => exact ⟨Unit, inferInstance, fun _ => f, fun _ => hf, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨ι, _, g, hm, he, hs⟩ := ih
    choose a b hab ha hb ha' hb' using fun i => split_at (g i) (hm i) x
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim a b, ?_, ?_, ?_⟩
    · rintro (i|i)
      · exact ha i
      · exact hb i
    · intro z
      rw [Fintype.sum_sum_type, ← he, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hab i) z
    · have h (i : ι) (z : X) (hz : z ∈ xs) :=
        saturated (ha i) (hb i) (x := z) (by rw [hab]; exact hs i z hz)
      rintro (i|i) z hz <;> rcases List.mem_cons.mp hz with rfl|hz
      · exact ha' i
      · exact (h i z hz).1
      · exact hb' i
      · exact (h i z hz).2

end BL.F1
