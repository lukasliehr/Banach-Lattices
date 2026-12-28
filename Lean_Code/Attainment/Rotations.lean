import Mathlib
import Lean_Code.Core.Order

/-!
# Orthogonal frames and their use in an ordered vector space

Reflections provide a cover of the unit sphere. Choosing any one axis
from each resulting frame gives a spanning family. This observation
allows the scalar cover to be used in a vector lattice by finite meets
and interval decomposition alone.
-/

namespace BL.R7

open scoped InnerProductSpace
open Set

local notation "V" => Fin 3 → ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- For each point, reflect its Euclidean vector onto the positive
diagonal. The coordinates of the resulting vector have a uniform
lower bound on the sup-norm unit sphere. -/
private theorem pointwiseFrames :
    ∃ (U : V → (V ≃ₗ[ℝ] V)) (c : ℝ), 0 < c ∧
      (∀ a x, U a x ⬝ᵥ U a x = x ⬝ᵥ x) ∧
      ∀ x : V, ‖x‖ = 1 → ∀ i, c < |U x x i| := by
  let e : V ≃ₗ[ℝ] E3 := (WithLp.linearEquiv 2 ℝ V).symm
  have he (x : V) : ‖x‖ ≤ ‖e x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (e x) i
  have he1 : 0 < ‖e 1‖ := norm_pos_iff.mpr (by simp)
  let d (x : V) := ‖e x‖ / ‖e 1‖
  let R (x : V) : E3 ≃ₗᵢ[ℝ] E3 := Submodule.reflection (ℝ ∙ (e x - d x • e 1))ᗮ
  have hR (x : V) : R x (e x) = d x • e 1 := by
    apply Submodule.reflection_sub
    have hd : 0 ≤ d x := div_nonneg (norm_nonneg _) he1.le
    rw [norm_smul, Real.norm_of_nonneg hd]
    exact (div_mul_cancel₀ _ he1.ne').symm
  let U (x : V) : V ≃ₗ[ℝ] V := (e.trans (R x).toLinearEquiv).trans e.symm
  have dot (z : E3) : e.symm z ⬝ᵥ e.symm z = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  refine ⟨U, (1 / ‖e 1‖) / 2, by positivity, ?_, ?_⟩
  · intro a x
    change e.symm (R a (e x)) ⬝ᵥ e.symm (R a (e x)) = _
    rw [dot, LinearIsometryEquiv.norm_map, ← dot, LinearEquiv.symm_apply_apply]
  · intro x hx i
    change _ < |e.symm (R x (e x)) i|
    rw [hR, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    have h := div_le_div_of_nonneg_right (he x) he1.le
    rw [hx] at h
    exact (half_lt_self (by positivity : 0 < 1 / ‖e 1‖)).trans_le
      (h.trans (le_abs_self _))

/-- A nonempty finite list of Euclidean orthogonal frames covers the sphere
with a uniform positive lower bound for every rotated coordinate. -/
theorem cover :
    ∃ (m : ℕ) (_ : 0 < m) (U : Fin m → (V ≃ₗ[ℝ] V)),
      (∀ r x, U r x ⬝ᵥ U r x = x ⬝ᵥ x) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : V, ∃ r : Fin m, ∀ i, c * ‖x‖ ≤ |U r x i| := by
  classical
  obtain ⟨U, c, hc, ho, hp⟩ := pointwiseFrames
  let W (a : V) := ⋂ i : Fin 3, {x : V | c < |U a x i|}
  have hw (a : V) : IsOpen (W a) := by
    apply isOpen_iInter_of_finite
    intro i
    have hcont : Continuous (U a) := (U a).toLinearMap.continuous_of_finiteDimensional
    exact isOpen_lt continuous_const ((continuous_apply i).comp hcont).abs
  have hcov : Metric.sphere (0 : V) 1 ⊆ ⋃ a, W a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, mem_iInter.mpr ?_⟩
    exact hp x (by simpa only [Metric.mem_sphere, dist_zero_right] using hx)
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover W hw hcov
  have hit {x : V} (hx : ‖x‖ = 1) : ∃ a : s, ∀ i, c < |U a x i| := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs (show x ∈ Metric.sphere (0 : V) 1 by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx))
    obtain ⟨has, haw⟩ := mem_iUnion.mp ha
    exact ⟨⟨a, has⟩, fun i => mem_iInter.mp haw i⟩
  obtain ⟨a, _⟩ := hit (x := 1) (by simp)
  refine ⟨s.card, Finset.card_pos.mpr ⟨a, a.property⟩,
    fun r => U (s.equivFin.symm r), fun r => ho _, c, hc, ?_⟩
  intro x
  by_cases hx : x = 0
  · exact ⟨s.equivFin a, fun i => by simp [hx]⟩
  have hpos := norm_pos_iff.mpr hx
  obtain ⟨b, hb⟩ := hit (x := ‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
  refine ⟨s.equivFin b, ?_⟩
  intro i
  simp only [Equiv.symm_apply_apply]
  have hi := hb i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at hi
  rw [mul_comm]
  exact (lt_inv_mul_iff₀ hpos).mp hi |>.le

/-- Polarization of the stated norm preservation. -/
theorem frame_dot (U : V ≃ₗ[ℝ] V) (ho : ∀ x, U x ⬝ᵥ U x = x ⬝ᵥ x) (x y : V) :
    U x ⬝ᵥ U y = x ⬝ᵥ y := by
  have h := ho (x + y)
  simp only [map_add, add_dotProduct, dotProduct_add, ho] at h
  rw [dotProduct_comm (U y) (U x), dotProduct_comm y x] at h
  linarith

private theorem dot_representation (l : V →ₗ[ℝ] ℝ) :
    ∃ z : V, ∀ x, l x = z ⬝ᵥ x := by
  refine ⟨fun i => l (Pi.single i 1), ?_⟩
  intro x
  have hx : ∑ i, x i • (Pi.single i 1 : V) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    l x = l (∑ i, x i • (Pi.single i 1 : V)) := congrArg l hx.symm
    _ = _ := by simp [dotProduct, mul_comm]

/-- Every choice of one axis per frame spans the original space. A
functional vanishing on the selected axes would violate the cover. -/
private theorem frame_span {m : ℕ} (U : Fin m → (V ≃ₗ[ℝ] V))
    (ho : ∀ r x, U r x ⬝ᵥ U r x = x ⬝ᵥ x)
    {c : ℝ} (hc : 0 < c)
    (hcov : ∀ x : V, ∃ r : Fin m, ∀ i, c * ‖x‖ ≤ |U r x i|)
    (p : Fin m → Fin 3) :
    Submodule.span ℝ (range fun r => (U r).symm (Pi.single (p r) 1)) = ⊤ := by
  by_contra h
  obtain ⟨l, hl, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨z, hz⟩ := dot_representation l
  have hn : z ≠ 0 := by
    intro hzero
    apply hl
    ext x
    simp [hz, hzero]
  obtain ⟨r, hr⟩ := hcov z
  have hzero : l ((U r).symm (Pi.single (p r) 1)) = 0 :=
    hker (Submodule.subset_span (mem_range_self r))
  rw [hz, ← frame_dot (U r) (ho r), LinearEquiv.apply_symm_apply,
    dotProduct_single_one] at hzero
  have hpos := hr (p r)
  rw [hzero, abs_zero] at hpos
  exact (mul_pos hc (norm_pos_iff.mpr hn)).not_ge hpos

section Lattice

variable {m : ℕ} {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]

/-- Take the infimum in each row separately by holding the remaining
choices fixed. This is a finite order argument, valid in any lattice group. -/
private theorem le_sum_row_inf (F : Fin m → Fin 3 → L) (s : Finset (Fin m)) (z : L)
    (h : ∀ p : Fin m → Fin 3, z ≤ ∑ r ∈ s, F r (p r)) :
    z ≤ ∑ r ∈ s, Finset.univ.inf' Finset.univ_nonempty (F r) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa using h (fun _ => 0)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← sub_le_iff_le_add]
    apply Finset.le_inf'
    intro i _
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply ih
    intro p
    rw [sub_le_iff_le_add']
    have hp := h (Function.update p a i)
    rw [Finset.sum_insert ha, Function.update_self] at hp
    have hsum : ∑ r ∈ s, F r (Function.update p a i r) = ∑ r ∈ s, F r (p r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (show r ≠ a from ne_of_mem_of_not_mem hr ha)]
    rwa [hsum] at hp

variable [Module ℝ L]

/-- An operator annihilating the intervals of a positive family also
annihilates the interval of their sum, by signed Riesz decomposition. -/
private theorem annihilate_sum (Q : L →ₗ[ℝ] V) (w : Fin m → L)
    (hw : ∀ r, 0 ≤ w r) (hz : ∀ r y, |y| ≤ w r → Q y = 0)
    (s : Finset (Fin m)) (z : L) (h : |z| ≤ ∑ r ∈ s, w r) : Q z = 0 := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.sum_empty] at h
    have he : z = 0 := ((le_abs_self z).trans h).antisymm
      (neg_nonpos.mp ((neg_le_abs z).trans h))
    rw [he, map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨y, hy, hzy⟩ := BL.split_abs (hw a) (Finset.sum_nonneg fun r _ => hw r) h
    have hk := ih (z - y) hzy
    rwa [map_sub, hz a y hy, sub_zero] at hk

variable [PosSMulMono ℝ L]

private theorem abs_smul_bound (b : ℝ) (hb : |b| ≤ 1) (v : L) :
    |b • v| ≤ |v| := by
  have aux (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : |a • v| ≤ |v| := by
    have hv : a • |v| ≤ |v| := by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right ha' (abs_nonneg v)
    rw [abs_le', ← smul_neg]
    exact ⟨(smul_le_smul_of_nonneg_left (le_abs_self v) ha).trans hv,
      (smul_le_smul_of_nonneg_left (neg_le_abs v) ha).trans hv⟩
  rcases le_total 0 b with h | h
  · exact aux b h ((le_abs_self _).trans hb)
  · simpa only [neg_smul, abs_neg] using
      aux (-b) (neg_nonneg.mpr h) ((neg_le_abs _).trans hb)

end Lattice

/-- Transfer a finite cover by orthogonal frames to a real vector lattice.
For each fixed vector, finitely many spanning representations admit one
common scale at which all coefficients have modulus at most one. -/
theorem transfer {L : Type*} [AddCommGroup L] [Module ℝ L] [Lattice L]
    [IsOrderedAddMonoid L] [PosSMulMono ℝ L]
    {m : ℕ} (U : Fin m → (V ≃ₗ[ℝ] V))
    (ho : ∀ r x, U r x ⬝ᵥ U r x = x ⬝ᵥ x)
    {c : ℝ} (hc : 0 < c)
    (hcov : ∀ x : V, ∃ r : Fin m, ∀ i, c * ‖x‖ ≤ |U r x i|)
    (A : V →ₗ[ℝ] L) (Q : L →ₗ[ℝ] V)
    (hQ : ∀ r y, (∀ i, |y| ≤ |A ((U r).symm (Pi.single i 1))|) → Q y = 0) :
    ∀ x, Q (A x) = 0 := by
  intro x
  let axis (r : Fin m) (i : Fin 3) := (U r).symm (Pi.single i 1)
  have repr (p : Fin m → Fin 3) :
      ∃ b : Fin m → ℝ, ∑ r, b r • axis r (p r) = x := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [show Submodule.span ℝ (range fun r => axis r (p r)) = ⊤ from
      frame_span U ho hc hcov p]
    exact Submodule.mem_top
  choose b hb using repr
  obtain ⟨K, hK⟩ := Finite.bddAbove_range (fun q : (Fin m → Fin 3) × Fin m => |b q.1 q.2|)
  let M := max K 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hscale (p : Fin m → Fin 3) (r : Fin m) : |M⁻¹ * b p r| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_one]
    exact (hK (mem_range_self (p, r))).trans (le_max_left _ _)
  let F (r : Fin m) (i : Fin 3) := |A (axis r i)|
  let w (r : Fin m) := Finset.univ.inf' Finset.univ_nonempty (F r)
  have hdom : |M⁻¹ • A x| ≤ ∑ r, w r := by
    apply le_sum_row_inf F
    intro p
    calc
      |M⁻¹ • A x| = |∑ r, (M⁻¹ * b p r) • A (axis r (p r))| := by
        rw [← hb p, map_sum, Finset.smul_sum]
        simp only [map_smul, smul_smul]
      _ ≤ ∑ r, |(M⁻¹ * b p r) • A (axis r (p r))| := BL.abs_sum_le _ _
      _ ≤ ∑ r, F r (p r) := Finset.sum_le_sum fun r _ => abs_smul_bound _ (hscale p r) _
  have hw (r : Fin m) : 0 ≤ w r :=
    Finset.le_inf' _ _ (fun i _ => abs_nonneg _)
  have hkill (r : Fin m) (y : L) (hy : |y| ≤ w r) : Q y = 0 := by
    exact hQ r y fun i => hy.trans (Finset.inf'_le (F r) (Finset.mem_univ i))
  have hz := annihilate_sum Q w hw hkill Finset.univ _ hdom
  rw [map_smul, smul_eq_zero] at hz
  exact hz.resolve_left (inv_ne_zero hM.ne')

end BL.R7
