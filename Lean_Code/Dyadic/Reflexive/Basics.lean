import Lean_Code.Dyadic.Reflexive.Interval

/-! # Reflexivity under retractions, and separability of the dual -/

open Set TopologicalSpace
noncomputable section

namespace BL.Q8

/-- The real Riesz representation identifies a Hilbert space with its bidual. -/
theorem hilbert_reflexive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Reflexive H := by
  intro ξ
  let R : H →L[ℝ] Dual H := (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  obtain ⟨x, hx⟩ := (InnerProductSpace.toDual ℝ H).surjective (ξ.comp R)
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  change inner ℝ y x = ξ (R y)
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, hx]
  rfl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pull a bidual vector back along the adjoint of the retraction. -/
theorem Reflexive.retract (hr : Reflexive Y) (J : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (h : ∀ x, R (J x) = x) : Reflexive X := by
  intro ξ
  apply lift_of_adjoint_bound R hr ξ (‖ξ‖ * ‖J‖)
  intro f
  have he : (f.comp R).comp J = f := by ext x; simp [h]
  have hnorm := (f.comp R).opNorm_comp_le J
  rw [he] at hnorm
  exact (ξ.le_opNorm f).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg ξ)).trans_eq
    (by ring))

theorem Reflexive.transfer (hr : Reflexive X) (U : X ≃L[ℝ] Y) : Reflexive Y :=
  hr.retract U.symm.toContinuousLinearMap U.toContinuousLinearMap U.apply_symm_apply

theorem Reflexive.dual (hr : Reflexive X) : Reflexive (Dual X) := by
  intro ξ
  refine ⟨ξ.comp (incl X), ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨y, rfl⟩ := hr f
  rfl

/-- Norming functionals for a dense sequence in a separable reflexive space
have dense linear span in the dual. A missing point would yield a nonzero
quotient functional that annihilates this sequence. -/
theorem Reflexive.separableDual [SeparableSpace X] (hr : Reflexive X) :
    SeparableSpace (Dual X) := by
  let d := denseSeq X
  choose f hf he using fun n => exists_dual_vector'' ℝ (d n)
  let M := (Submodule.span ℝ (Set.range f)).topologicalClosure
  let : IsClosed (M : Set (Dual X)) := (Submodule.span ℝ (Set.range f)).isClosed_topologicalClosure
  have hz (x : X) (h : ∀ n, f n x = 0) : x = 0 := by
    let B := {y : X | ‖y‖ ≤ ‖y - x‖}
    have hc : IsClosed B := isClosed_le continuous_norm (continuous_id.sub continuous_const).norm
    have hm : Set.range d ⊆ B := by
      rintro _ ⟨n, rfl⟩
      change ‖d n‖ ≤ ‖d n - x‖
      have hb := (f n).le_of_opNorm_le (hf n) (d n - x)
      simpa [map_sub, he, h] using hb
    have hh : ‖x‖ ≤ ‖x - x‖ := closure_minimal hm hc (denseRange_denseSeq X x)
    exact norm_le_zero_iff.mp (by simpa using hh)
  have hall (g : Dual X) : g ∈ M := by
    obtain ⟨ψ, _, hψ⟩ := exists_dual_vector'' ℝ (M.mkQL g)
    obtain ⟨x, hx⟩ := hr (ψ.comp M.mkQL)
    have hfx (n) : f n x = 0 := by
      change incl X x (f n) = 0
      have hq : M.mkQL (f n) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr
        ((Submodule.span ℝ _).le_topologicalClosure (Submodule.subset_span (mem_range_self n)))
      rw [hx, ContinuousLinearMap.comp_apply, hq, map_zero]
    have hn : ψ (M.mkQL g) = 0 := by
      change (ψ.comp M.mkQL) g = 0
      rw [← hx, hz x hfx, map_zero]
      rfl
    apply (Submodule.Quotient.mk_eq_zero M).mp
    have hzero : ‖M.mkQL g‖ = 0 := hψ.symm.trans hn
    exact (norm_eq_zero (a := M.mkQL g)).mp hzero
  apply isSeparable_univ_iff.mp
  exact ((Set.countable_range f).isSeparable.span (R := ℝ)).closure.mono (fun g _ => hall g)

end BL.Q8
