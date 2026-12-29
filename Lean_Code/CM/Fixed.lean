import Lean_Code.CM.General.Fixed

/-! # The fixed-input bound for nested real Banach couples

Use the general open mapping theorem for couple presentations, with
the larger endpoint as the common sum and its inclusion the identity.
-/

open Set
namespace BL.CM

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y)

/-- With the identity as second inclusion, every decomposition is
determined by the choice of its first component. -/
theorem kGeneral_nested (t : ℝ) (x : Y) :
    KGeneral ι (ContinuousLinearMap.id ℝ Y) t x = K ι t x := by
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨a,b,h,rfl⟩
    change ι a + b = x at h
    exact ⟨a,by simp only [← h,add_sub_cancel_left]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,x - ι a,add_sub_cancel _ _,rfl⟩

/-- For a fixed input, including zero, a Calderón couple has one
bound for all outputs with smaller K-functional. No additional lattice
hypotheses are needed on either endpoint. -/
theorem fixedInput [CompleteSpace X] [CompleteSpace Y] (_hi : ‖ι‖ ≤ 1)
    (hcal : ∀ x y : Y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) → ∃ U V, Sends ι x y U V)
    (x : Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) →
      ∃ U V, Sends ι x y U V ∧ max ‖U‖ ‖V‖ ≤ C := by
  have hs : SpansSum ι (ContinuousLinearMap.id ℝ Y) :=
    fun z => ⟨0,z,by simp⟩
  have hcal' (u v : Y) (h : ∀ t : ℝ, 0 < t →
      KGeneral ι (ContinuousLinearMap.id ℝ Y) t v ≤
        KGeneral ι (ContinuousLinearMap.id ℝ Y) t u) :
      ∃ A B, ∃ T : Y →L[ℝ] Y, SendsGeneral ι (ContinuousLinearMap.id ℝ Y) u v A B T := by
    obtain ⟨A,B,hAB,hB⟩ := hcal u v (by simpa only [kGeneral_nested] using h)
    exact ⟨A,B,B,hAB,fun _ => rfl,hB⟩
  obtain ⟨C,hC,h⟩ := fixedInputGeneral ι (ContinuousLinearMap.id ℝ Y) hs hcal' x
  refine ⟨C,hC,fun y hy => ?_⟩
  obtain ⟨A,B,T,⟨hA,hB,hT⟩,hb⟩ := h y (by simpa only [kGeneral_nested] using hy)
  have he : T = B := ContinuousLinearMap.ext hB
  subst T
  exact ⟨A,B,⟨hA,hT⟩,hb⟩

end BL.CM
