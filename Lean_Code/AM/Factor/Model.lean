import Lean_Code.AM.Factor.Octagon
import Lean_Code.AM.Factor.Lattice

/-!
# A finite orthonormal family on an octagon and independent signs

The same finite sample space is used for every Hilbert component.
Coordinate permutations implement all the rotations needed for a profile.
-/

open scoped RealInnerProductSpace
noncomputable section

namespace BL.Q1.Model

abbrev Ω (N : ℕ) := (Fin N → Bool) × Oct
abbrev Hilbert (N : ℕ) := E (Ω N)
abbrev F (N : ℕ) := Option (Fin N) → Hilbert N

variable {N : ℕ}

/-- The two raw coordinate functions on the octagon. -/
def raw (N : ℕ) (i : Fin 2) : Hilbert N :=
  WithLp.toLp 2 (fun p : Ω N => vertex p.2 i)

private theorem norm_permute {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (x : E ι) :
    ‖permute e x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, permute_inner]

private theorem raw_norm (N : ℕ) (i : Fin 2) : ‖raw N i‖ = ‖raw N 0‖ := by
  let e : Equiv.Perm (Ω N) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (2 : Oct))
  have he : permute e (raw N 1) = raw N 0 :=
    PiLp.ext (fun p => vertex_turn p.2)
  fin_cases i
  · rfl
  · exact (norm_permute e (raw N 1)).symm.trans (congrArg norm he)

private theorem raw_pos (N : ℕ) : 0 < ‖raw N 0‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hw := congrArg (fun x : Hilbert N => x (fun _ => false, 0)) h
  change vertex 0 0 = 0 at hw
  simp [vertex_zero] at hw

/-- Both coordinates use one common normalization. -/
def base (N : ℕ) (i : Fin 2) : Hilbert N := ‖raw N 0‖⁻¹ • raw N i

lemma base_norm (N : ℕ) (i : Fin 2) : ‖base N i‖ = 1 := by
  rw [base, norm_smul, Real.norm_of_nonneg (by positivity), raw_norm N i,
    inv_mul_cancel₀ (raw_pos N).ne']

/-- The extra coordinates choose independent reflections of the sine. -/
def basis : Option (Fin N) → Hilbert N
  | none => base N 0
  | some k => WithLp.toLp 2 (fun w : Ω N =>
      if w.1 k then base N 1 w else -base N 1 w)

def lin (N : ℕ) : Plane →ₗ[ℝ] Hilbert N where
  toFun t := t 0 • base N 0 + t 1 • base N 1
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c x := by simp only [Pi.smul_apply, smul_add, smul_smul, RingHom.id_apply,
    smul_eq_mul]

theorem lin_apply (t : Plane) (p : Ω N) :
    lin N t p = ‖raw N 0‖⁻¹ * (t 0 * vertex p.2 0 + t 1 * vertex p.2 1) := by
  change t 0 * (‖raw N 0‖⁻¹ * vertex p.2 0) +
    t 1 * (‖raw N 0‖⁻¹ * vertex p.2 1) = _
  ring

/-- First reflect according to sign k, then translate by the selected angle. -/
def relabel (s : Fin 3) (k : Fin N) : Equiv.Perm (Ω N) :=
  Equiv.prodShear (Equiv.refl _) (fun σ =>
    (if σ k then Equiv.refl Oct else Equiv.neg Oct).trans (Equiv.addRight (s.val : Oct)))

theorem relabel_second (s : Fin 3) (k : Fin N) (p : Ω N) :
    (relabel s k p).2 = (if p.1 k then p.2 else -p.2) + (s.val : Oct) := by
  simp only [relabel, Equiv.prodShear_apply, Equiv.trans_apply]
  split <;> rfl

theorem relabel_u (s : Fin 3) (k : Fin N) :
    permute (relabel s k) (lin N (u s)) = basis none := by
  apply PiLp.ext
  intro w
  rw [permute_apply, lin_apply, relabel_second, project_u]
  change _ = ‖raw N 0‖⁻¹ * vertex w.2 0
  split
  · rfl
  · rw [vertex_neg_zero]

theorem relabel_v (s : Fin 3) (k : Fin N) :
    permute (relabel s k) (lin N (v s)) = basis (some k) := by
  apply PiLp.ext
  intro w
  rw [permute_apply, lin_apply, relabel_second, project_v]
  change _ = if w.1 k then ‖raw N 0‖⁻¹ * vertex w.2 1 else -(‖raw N 0‖⁻¹ * vertex w.2 1)
  split
  · rfl
  · rw [vertex_neg_one, mul_neg]

theorem relabel_lin (s : Fin 3) (k : Fin N) (t : Plane) :
    permute (relabel s k) (lin N t) =
      (t ⬝ᵥ u s) • basis none + (t ⬝ᵥ v s) • basis (some k) := by
  conv_lhs => rw [← frame_decomposition s t]
  simp only [map_add, map_smul, relabel_u, relabel_v]

theorem basis_norm (i : Option (Fin N)) : ‖basis i‖ = 1 := by
  cases i with
  | none => exact base_norm N 0
  | some k =>
    have h : lin N (v 0) = base N 1 := by
      change (0 : ℝ) • base N 0 + (1 : ℝ) • base N 1 = _
      simp
    rw [← relabel_v 0 k, norm_permute, h, base_norm]

private def flip (k : Fin N) : Equiv.Perm (Ω N) :=
  Equiv.prodCongr (Equiv.piCongrRight (fun i =>
    if i = k then Equiv.boolNot else Equiv.refl Bool)) (Equiv.refl Oct)

private lemma flip_sign (k : Fin N) :
    permute (flip k) (basis (some k)) = -basis (some k) := by
  apply PiLp.ext
  intro p
  have h : (flip k p).1 k = !(p.1 k) := by
    change (if k = k then Equiv.boolNot else Equiv.refl Bool) (p.1 k) = _
    rw [if_pos rfl]
    rfl
  change (if (flip k p).1 k then base N 1 p else -base N 1 p) =
    -(if p.1 k then base N 1 p else -base N 1 p)
  rw [h]
  cases p.1 k <;> simp

private lemma flip_other (k : Fin N) (i : Option (Fin N)) (hi : i ≠ some k) :
    permute (flip k) (basis i) = basis i := by
  cases i with
  | none => rfl
  | some j =>
    apply PiLp.ext
    intro p
    have h : (flip k p).1 j = p.1 j := by
      change (if j = k then Equiv.boolNot else Equiv.refl Bool) (p.1 j) = _
      rw [if_neg (show j ≠ k from fun e => hi (congrArg some e))]
      rfl
    change (if (flip k p).1 j then base N 1 p else -base N 1 p) =
      (if p.1 j then base N 1 p else -base N 1 p)
    rw [h]

private lemma cross (k : Fin N) (i : Option (Fin N)) (hi : i ≠ some k) :
    ⟪basis (some k), basis i⟫ = 0 := by
  have h := permute_inner (flip k) (basis (some k)) (basis i)
  rw [flip_sign, flip_other k i hi, inner_neg_left] at h
  linarith

theorem basis_inner (i j : Option (Fin N)) :
    ⟪basis i, basis j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, real_inner_self_eq_norm_sq, basis_norm, one_pow]
  rw [if_neg h]
  cases i with
  | some k => exact cross k j (Ne.symm h)
  | none =>
    rcases j with _ | k
    · exact (h rfl).elim
    · rw [real_inner_comm]
      exact cross k none h

end BL.Q1.Model
