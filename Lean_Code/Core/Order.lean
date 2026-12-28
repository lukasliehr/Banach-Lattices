import Mathlib

/-! # Real Banach lattices and order intervals

We use the existing norm, order and scalar action. The solid norm is
`HasSolidNorm`, and the lattice order is compatible with the linear
structure via `IsOrderedAddMonoid` and `PosSMulMono ℝ`.
-/

open scoped Pointwise

namespace BL

/-- Countable monotone order completeness. The witness is a least upper
bound in the space itself. No order continuity of the norm is assumed. -/
def IsDedekindSigmaComplete (X : Type*) [PartialOrder X] : Prop :=
  ∀ a : ℕ → X, Monotone a → BddAbove (Set.range a) → ∃ x, IsLUB (Set.range a) x

/-- A linear complemented embedding, with no order assumption on either map. -/
def IsComplementedIn (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (T : E →L[ℝ] X) (R : X →L[ℝ] E), ∀ x, R (T x) = x

def IsAMSpace (X : Type*) [NormedAddCommGroup X] [Lattice X] : Prop :=
  ∀ x y : X, 0 ≤ x → 0 ≤ y → ‖x ⊔ y‖ = max ‖x‖ ‖y‖

section Intervals

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

/-- Signed Riesz decomposition, in a form that also controls the error. -/
theorem split_abs {x a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ a + b) :
    ∃ z, |z| ≤ a ∧ |x - z| ≤ b := by
  obtain ⟨hp, hn⟩ := abs_le'.mp hx
  have h₁ : x - b ≤ a := sub_le_iff_le_add.mpr hp
  have h₂ : -a ≤ x + b := by
    rw [neg_le_iff_add_nonneg, add_assoc, add_comm b]
    exact neg_le_iff_add_nonneg'.mp hn
  let z := (x - b) ⊔ -a
  have hz : z ≤ x + b := sup_le ((sub_le_self x hb).trans (le_add_of_nonneg_right hb)) h₂
  refine ⟨z, abs_le'.mpr ⟨sup_le h₁ ((neg_nonpos.mpr ha).trans ha), ?_⟩, ?_⟩
  · exact neg_le.mp (show -a ≤ z from le_sup_right)
  · rw [abs_le', neg_sub]
    constructor
    · exact sub_le_comm.mp (show x - b ≤ z from le_sup_left)
    · exact sub_le_iff_le_add'.mpr hz

theorem interval_sum {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.Icc (-a) a + Set.Icc (-b) b = Set.Icc (-(a + b)) (a + b) := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨by rw [neg_add]; exact add_le_add hu hv, add_le_add hu' hv'⟩
  · rintro ⟨h, h'⟩
    obtain ⟨z, h₁, h₂⟩ := split_abs ha hb (abs_le'.mpr ⟨h', neg_le.mp h⟩)
    rw [abs_le'] at h₁ h₂
    exact ⟨z, ⟨neg_le.mp h₁.2, h₁.1⟩, x - z, ⟨neg_le.mp h₂.2, h₂.1⟩, add_sub_cancel ..⟩

theorem interval_sum_pos {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.Icc 0 a + Set.Icc 0 b = Set.Icc 0 (a + b) := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨add_nonneg hu hv, add_le_add hu' hv'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨x ⊓ a, ⟨le_inf hx ha, inf_le_right⟩, x - x ⊓ a,
      ⟨sub_nonneg.mpr inf_le_left, ?_⟩, add_sub_cancel ..⟩
    rw [sub_le_comm]
    exact le_inf (sub_le_self x hb) (sub_le_iff_le_add.mpr hx')

theorem abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → X) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  rw [abs_le', ← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_le_sum (fun i _ => le_abs_self _),
    Finset.sum_le_sum (fun i _ => neg_le_abs _)⟩

end Intervals

/-- The order on continuous real functions is compatible with the sup norm. -/
instance continuousMapSolid (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    HasSolidNorm C(K, ℝ) where
  solid := by
    intro f g h
    apply (f.norm_le (norm_nonneg _)).mpr
    intro t
    apply le_trans _ (g.norm_coe_le_norm t)
    simpa only [Real.norm_eq_abs, ContinuousMap.abs_apply] using ContinuousMap.le_def.mp h t

end BL

