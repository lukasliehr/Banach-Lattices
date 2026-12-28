import Lean_Code.AM.Cubes.Perturb
import Lean_Code.AM.Sum.Defs

/-! # Local cubes in a c₀ sum -/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q1
variable (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]

namespace C0

private abbrev Keys (m : ℕ) (r : ℕ → ℕ) := Σ i : Fin m, Fin (r i.val)

private def join (m : ℕ) (r : ℕ → ℕ) (R : ∀ i, (Fin (r i) → ℝ) →ₗ[ℝ] E i) :
    (Keys m r → ℝ) →ₗ[ℝ] C0 E where
  toFun a := mkFinite E (fun n =>
    if h : n < m then R n (fun j => a ⟨⟨n,h⟩,j⟩) else 0) (range m)
    (fun n hn => dif_neg (mt mem_range.mpr hn))
  map_add' a b := by
    apply C0.ext E
    intro n
    rw [map_add, proj_mkFinite, proj_mkFinite, proj_mkFinite]
    by_cases h : n < m
    · simp only [dif_pos h]
      exact map_add (R n) (fun j => a ⟨⟨n,h⟩,j⟩) (fun j => b ⟨⟨n,h⟩,j⟩)
    · simp [h]
  map_smul' c a := by
    apply C0.ext E
    intro n
    rw [map_smul, proj_mkFinite, proj_mkFinite]
    by_cases h : n < m
    · simp only [dif_pos h]
      exact map_smul (R n) c (fun j => a ⟨⟨n,h⟩,j⟩)
    · simp [h]

private theorem proj_join (m : ℕ) (r : ℕ → ℕ) (R : ∀ i, (Fin (r i) → ℝ) →ₗ[ℝ] E i)
    (a : Keys m r → ℝ) (n : ℕ) :
    proj E n (join E m r R a) =
      if h : n < m then R n (fun j => a ⟨⟨n,h⟩,j⟩) else 0 := rfl

private theorem join_bound (m : ℕ) (r : ℕ → ℕ) (R : ∀ i, (Fin (r i) → ℝ) →ₗ[ℝ] E i)
    (hR : ∀ i a, ‖a‖ ≤ ‖R i a‖ ∧ ‖R i a‖ ≤ Real.sqrt 2 * ‖a‖)
    (a : Keys m r → ℝ) :
    ‖a‖ ≤ ‖join E m r R a‖ ∧ ‖join E m r R a‖ ≤ Real.sqrt 2 * ‖a‖ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    rintro ⟨i,j⟩
    let x := fun k : Fin (r i.val) => a ⟨i,k⟩
    have h := norm_proj_le E i.val (join E m r R a)
    rw [proj_join, dif_pos i.isLt] at h
    exact (norm_le_pi_norm x j).trans ((hR i.val x).1.trans h)
  · apply (norm_le_iff E _ _).mpr
    intro n
    rw [proj_join]
    split
    · next hn =>
      refine (hR n _).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm a _
    · rw [norm_zero]
      positivity

/-- Each finite family may be truncated at one common level and then
approximated by cubes in the remaining finitely many coordinates. -/
theorem approxCubes (hE : ∀ n, ApproxCubes (E n)) : ApproxCubes (C0 E) := by
  intro s ε hε
  have he := half_pos hε
  have hu : ∀ᶠ n in atTop, ∀ x ∈ s, ‖proj E n x‖ < ε / 2 :=
    (eventually_all_finset s).mpr (fun x _ => (tendsto E x).eventually_lt_const he)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hu
  choose r R hR hcover using fun n => hE n (s.image (proj E n)) (ε/2) he
  let U := cubeCoordinates (Keys m r)
  refine ⟨_,(join E m r R).comp U.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · intro a
    have h := join_bound E m r R hR (U a)
    rw [U.norm_map] at h
    exact h
  · intro x hx
    choose b hb using fun n => hcover n _ (mem_image_of_mem (proj E n) hx)
    let a : Keys m r → ℝ := fun j => b j.1.val j.2
    refine ⟨U.symm a,?_⟩
    change ‖x - join E m r R (U (U.symm a))‖ < ε
    rw [U.apply_symm_apply]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (norm_le_iff E _ _).mpr
    intro n
    rw [map_sub, proj_join]
    split
    · exact (hb n).le
    · next hn =>
      rw [sub_zero]
      exact (hm n (le_of_not_gt hn) x hx).le

theorem localCubes [∀ n, CompleteSpace (E n)] (hE : ∀ n, ApproxCubes (E n)) :
    LocalCubes (C0 E) :=
  perturb (approxCubes E hE)

end C0
end BL.Q1
end
