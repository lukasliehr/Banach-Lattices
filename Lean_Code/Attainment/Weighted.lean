import Mathlib

/-!
# Equivalent norms on convergent sequences of triples

Use continuous functions on the one-point compactification of the naturals.
The norm of a section is the supremum of its fiber norms. Uniform comparison
with the ordinary sup norm gives completeness and separability simultaneously.
-/

open Filter Topology
open scoped OnePoint
noncomputable section
namespace BL.R7

local notation "K" => OnePoint ℕ
local notation "V" => Fin 3 → ℝ

/-- A uniformly equivalent family of norms, including one at infinity. -/
structure Profile where
  size : K → V → ℝ
  low : ∀ i x, ‖x‖ ≤ 2 * size i x
  high : ∀ i x, size i x ≤ 2 * ‖x‖
  triangle : ∀ i x y, size i (x + y) ≤ size i x + size i y
  hom : ∀ i (a : ℝ) x, size i (a • x) = |a| * size i x

namespace Profile

variable (q : Profile)

def gauge (x : C(K, V)) : ℝ := ⨆ i : K, q.size i (x i)

theorem upper (x : C(K, V)) (i : K) :
    q.size i (x i) ≤ 2 * ‖x‖ :=
  (q.high _ _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm i) (by norm_num))

theorem at_le (x : C(K, V)) (i : K) : q.size i (x i) ≤ q.gauge x :=
  le_ciSup (show BddAbove (Set.range fun j => q.size j (x j)) from
    ⟨2 * ‖x‖, by rintro _ ⟨j,rfl⟩; exact q.upper x j⟩) i

theorem gauge_nonneg (x : C(K, V)) : 0 ≤ q.gauge x :=
  Real.iSup_nonneg (fun i => by linarith [q.low i (x i), norm_nonneg (x i)])

theorem norm_le_gauge (x : C(K, V)) : ‖x‖ ≤ 2 * q.gauge x :=
  (x.norm_le (mul_nonneg (by norm_num) (q.gauge_nonneg _))).mpr fun i =>
    (q.low i _).trans (mul_le_mul_of_nonneg_left (q.at_le x i) (by norm_num))

theorem gauge_smul (c : ℝ) (x : C(K, V)) : q.gauge (c • x) = |c| * q.gauge x := by
  unfold gauge
  rw [Real.mul_iSup_of_nonneg (abs_nonneg _)]
  exact iSup_congr fun i => q.hom i c (x i)

def fiberNorm : AddGroupNorm C(K, V) where
  toFun := q.gauge
  map_zero' := le_antisymm (by simpa using
    (show q.gauge 0 ≤ 2 * ‖(0 : C(K,V))‖ from ciSup_le (q.upper 0))) (q.gauge_nonneg _)
  add_le' x y := ciSup_le fun i =>
    (q.triangle i (x i) (y i)).trans (add_le_add (q.at_le x i) (q.at_le y i))
  neg' x := by simpa using q.gauge_smul (-1) x
  eq_zero_of_map_eq_zero' x h := by
    change q.gauge x = 0 at h
    exact norm_le_zero_iff.mp (by simpa [h] using q.norm_le_gauge x)

end Profile

/-- The order on this copy is the coordinate order. Only certain profiles
give solid norms for that order. -/
def Weighted (_q : Profile) := C(K, V)

namespace Weighted

variable {q : Profile}

instance : NormedAddCommGroup (Weighted q) := q.fiberNorm.toNormedAddCommGroup

instance : NormedSpace ℝ (Weighted q) where
  toModule := inferInstanceAs (Module ℝ C(K, V))
  norm_smul_le c x := by
    rw [Real.norm_eq_abs]
    exact (q.gauge_smul c x).le

def forget (q : Profile) : Weighted q ≃ₗ[ℝ] C(K,V) :=
  LinearEquiv.refl ℝ _

def equivalence (q : Profile) : Weighted q ≃L[ℝ] C(K,V) :=
  (forget q).toContinuousLinearEquivOfBounds 2 2
    (fun x => q.norm_le_gauge x) (fun x => ciSup_le (q.upper x))

instance : CompleteSpace (Weighted q) := by
  let e := equivalence q
  let u : Weighted q ≃ᵤ C(K,V) :=
    ⟨e.toLinearEquiv.toEquiv, e.toContinuousLinearMap.uniformContinuous,
      e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact u.completeSpace_iff.mpr inferInstance

instance : TopologicalSpace.SeparableSpace (Weighted q) :=
  (equivalence q).symm.surjective.denseRange.separableSpace (equivalence q).symm.continuous

local instance : HasSolidNorm V where
  solid := by
    intro x y h
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
    intro i
    apply le_trans _ (norm_le_pi_norm y i)
    simp only [Real.norm_eq_abs]
    exact h i

instance : Lattice (Weighted q) := inferInstanceAs (Lattice C(K,V))

instance : IsOrderedAddMonoid (Weighted q) := inferInstanceAs (IsOrderedAddMonoid C(K,V))

instance : PosSMulMono ℝ (Weighted q) where
  smul_le_smul_of_nonneg_left := by
    intro a ha x y h
    exact fun i j => mul_le_mul_of_nonneg_left (h i j) ha

theorem solid (hs : ∀ i x y, (∀ j, |x j| ≤ |y j|) → q.size i x ≤ q.size i y) :
    HasSolidNorm (Weighted q) where
  solid := by
    intro x y h
    exact ciSup_le fun i => (hs i (forget q x i) (forget q y i)
      (fun j => h i j)).trans (q.at_le y i)

theorem bound (x : Weighted q) (i : K) : q.size i (forget q x i) ≤ ‖x‖ :=
  q.at_le _ _

theorem norm_le {x : Weighted q} {r : ℝ} (h : ∀ i, q.size i (forget q x i) ≤ r) :
    ‖x‖ ≤ r :=
  ciSup_le h

end Weighted
end BL.R7

