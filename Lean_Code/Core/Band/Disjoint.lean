import Lean_Code.Core.Band.Defs
import Lean_Code.Free.Upgrade.Majorant

/-! # Disjoint complements and the bands they generate -/

open Set
open scoped Pointwise
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

namespace DisjointVec
variable {x y z : X}

omit [IsOrderedAddMonoid X] in
theorem symm (h : DisjointVec x y) : DisjointVec y x := by
  unfold DisjointVec at *
  rwa [inf_comm]

theorem of_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : DisjointVec x y ↔ x ⊓ y = 0 := by
  rw [DisjointVec, abs_of_nonneg hx, abs_of_nonneg hy]

theorem zero_left (x : X) : DisjointVec 0 x := by
  rw [DisjointVec, abs_zero, inf_eq_left.mpr (abs_nonneg x)]

theorem zero_right (x : X) : DisjointVec x 0 := (zero_left x).symm

theorem eq_zero (h : DisjointVec x x) : x = 0 := by
  rw [DisjointVec, inf_idem] at h
  exact le_antisymm ((le_abs_self x).trans h.le) (neg_nonpos.mp ((neg_le_abs x).trans h.le))

theorem mono_left (h : DisjointVec x y) (hz : |z| ≤ |x|) : DisjointVec z y :=
  le_antisymm ((inf_le_inf_right _ hz).trans_eq h)
    (le_inf (abs_nonneg _) (abs_nonneg _))

theorem mono_right (h : DisjointVec x y) (hz : |z| ≤ |y|) : DisjointVec x z :=
  (h.symm.mono_left hz).symm

theorem add_left (h : DisjointVec x z) (h' : DisjointVec y z) : DisjointVec (x+y) z := by
  let a := |x+y| ⊓ |z|
  have hp : 0 ≤ a := le_inf (abs_nonneg _) (abs_nonneg _)
  have hm : a ∈ Icc 0 (|x| + |y|) := ⟨hp, inf_le_left.trans (abs_add_le _ _)⟩
  rw [← interval_sum_pos (abs_nonneg x) (abs_nonneg y)] at hm
  obtain ⟨u, hu, v, hv, he⟩ := hm
  have huv : u + v ≤ |z| := he.le.trans inf_le_right
  have hu' := le_inf hu.2 ((le_add_of_nonneg_right hv.1).trans huv)
  have hv' := le_inf hv.2 ((le_add_of_nonneg_left hu.1).trans huv)
  exact le_antisymm (he.ge.trans (add_nonpos (hu'.trans_eq h) (hv'.trans_eq h'))) hp

theorem add_right (h : DisjointVec z x) (h' : DisjointVec z y) : DisjointVec z (x+y) :=
  (h.symm.add_left h'.symm).symm

theorem abs_add (h : DisjointVec x y) : |x + y| = |x| + |y| := by
  refine le_antisymm (abs_add_le _ _) ?_
  have hsup := inf_add_sup |x| |y|
  have habs := sup_sub_inf_eq_abs_sub |x| |y|
  unfold DisjointVec at h
  rw [h, zero_add] at hsup
  rw [h, sub_zero, hsup] at habs
  rw [habs]
  simpa only [abs_neg, sub_neg_eq_add, add_comm] using abs_abs_sub_abs_le y (-x)

theorem nsmul_left (h : DisjointVec x y) (n : ℕ) : DisjointVec (n • x) y := by
  induction n with
  | zero => rw [zero_smul]; exact zero_left _
  | succ n ih => rw [succ_nsmul]; exact ih.add_left h

theorem smul_left [NormedSpace ℝ X] [PosSMulMono ℝ X] (h : DisjointVec x y) (r : ℝ) :
    DisjointVec (r • x) y := by
  obtain ⟨n, hn⟩ := exists_nat_gt |r|
  have he : DisjointVec |x| y := h.mono_left (abs_abs _).le
  apply (he.nsmul_left n).mono_left
  refine (F1.Upgrade.abs_smul_le _ _).trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact (smul_le_smul_of_nonneg_right hn.le (abs_nonneg _)).trans (le_abs_self _)

end DisjointVec

variable [NormedSpace ℝ X]
variable {S : Submodule ℝ X} {x y : X}

theorem IsLatticeIdeal.abs_mem (hS : IsLatticeIdeal S) (hx : x ∈ S) : |x| ∈ S :=
  hS hx (abs_abs x).le

theorem IsLatticeIdeal.nonneg_mem (hS : IsLatticeIdeal S) (hy : y ∈ S)
    (hx : 0 ≤ x) (hxy : x ≤ y) : x ∈ S :=
  hS hy ((abs_of_nonneg hx).le.trans (hxy.trans (le_abs_self _)))

theorem IsLatticeIdeal.posPart_mem (hS : IsLatticeIdeal S) (hx : x ∈ S) : x⁺ ∈ S :=
  hS.nonneg_mem (hS.abs_mem hx) (posPart_nonneg x)
    (sup_le (le_abs_self x) (abs_nonneg x))

theorem IsLatticeIdeal.negPart_mem (hS : IsLatticeIdeal S) (hx : x ∈ S) : x⁻ ∈ S :=
  hS.nonneg_mem (hS.abs_mem hx) (negPart_nonneg x)
    (sup_le (neg_le_abs x) (abs_nonneg x))

theorem IsLatticeIdeal.sup_mem (hS : IsLatticeIdeal S) (hx : x ∈ S) (hy : y ∈ S) :
    x ⊔ y ∈ S := by
  rw [sup_eq_add_posPart_sub]
  exact S.add_mem hy (hS.posPart_mem (S.sub_mem hx hy))

variable [PosSMulMono ℝ X]

/-- The submodule of vectors disjoint from every vector of `s`. -/
def disjointComplement (s : Set X) : Submodule ℝ X where
  carrier := {x | ∀ y ∈ s, DisjointVec x y}
  zero_mem' := fun _ _ => DisjointVec.zero_left _
  add_mem' hx hy := fun z hz => (hx z hz).add_left (hy z hz)
  smul_mem' r _ hx := fun z hz => (hx z hz).smul_left r

theorem mem_disjointComplement {s : Set X} :
    x ∈ disjointComplement s ↔ ∀ y ∈ s, DisjointVec x y := Iff.rfl

theorem disjointComplement_ideal (s : Set X) : IsLatticeIdeal (disjointComplement s) :=
  fun _ _ hy h z hz => (hy z hz).mono_left h

/-- Disjointness from a fixed positive vector survives positive suprema,
independently of the existence of other suprema in the lattice. -/
theorem disjointComplement_band (s : Set X) : IsBand (disjointComplement s) := by
  refine ⟨disjointComplement_ideal s, ?_⟩
  intro t hn hsub hpos z hz y hy
  obtain ⟨a, ha⟩ := hn
  have hz0 := (hpos _ ha).trans (hz.1 ha)
  let q := |z| ⊓ |y|
  have hq : 0 ≤ q := le_inf (abs_nonneg _) (abs_nonneg _)
  have hqz : q ≤ z := inf_le_left.trans_eq (abs_of_nonneg hz0)
  have hle : z ≤ z - q := by
    apply hz.2
    intro x hx
    have hd : DisjointVec x y := hsub hx y hy
    have hd' : x ⊓ q = 0 := (DisjointVec.of_nonneg (hpos x hx) hq).mp
      (hd.mono_right ((abs_of_nonneg hq).le.trans inf_le_right))
    rw [le_sub_iff_add_le, ← inf_add_sup x q, hd', zero_add]
    exact sup_le (hz.1 hx) hqz
  exact le_antisymm ((le_sub_self_iff _).mp hle) hq

/-- The double disjoint complement, the band generated by a set. -/
def bandGenerated (s : Set X) : Submodule ℝ X :=
  disjointComplement (disjointComplement s : Set X)

theorem bandGenerated_band (s : Set X) : IsBand (bandGenerated s) :=
  disjointComplement_band _

theorem subset_bandGenerated (s : Set X) : s ⊆ bandGenerated s :=
  fun _ hx _ hy => (hy _ hx).symm

theorem bandGenerated_mono {s t : Set X} (h : s ⊆ t) : bandGenerated s ≤ bandGenerated t :=
  fun _ hx y hy => hx y (fun _ hz => hy _ (h hz))

abbrev principalBand (u : X) := bandGenerated ({u} : Set X)

theorem mem_principalBand (u : X) : u ∈ principalBand u :=
  subset_bandGenerated _ (mem_singleton _)

end BL
