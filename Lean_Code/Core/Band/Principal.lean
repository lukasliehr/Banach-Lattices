import Lean_Code.Core.Band.Existence

/-! # Principal bands and order limits of truncations -/

open Set
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

theorem principalBand_mono (hc : IsDedekindComplete X) {u v : X} (h : |u| ≤ |v|) :
    principalBand u ≤ principalBand v := by
  apply bandGenerated_le hc (bandGenerated_band _)
  exact Set.singleton_subset_iff.mpr ((bandGenerated_band _).ideal (mem_principalBand v) h)

variable [HasSolidNorm X]

def principalProj (hc : IsDedekindComplete X) (u : X) : X →L[ℝ] X :=
  bandProj hc (bandGenerated_band ({u} : Set X))

theorem principalProj_is (hc : IsDedekindComplete X) (u : X) :
    IsBandProjection (principalProj hc u) := bandProj_is hc _

theorem principalProj_mem (hc : IsDedekindComplete X) (u x : X) :
    principalProj hc u x ∈ principalBand u := bandProj_mem hc _ _

theorem principalProj_range (hc : IsDedekindComplete X) (u : X) :
    bandRange (principalProj hc u) = principalBand u := bandProj_range hc _

theorem principalProj_fixed (hc : IsDedekindComplete X) {u x : X} (hx : x ∈ principalBand u) :
    principalProj hc u x = x := bandProj_fixed hc _ hx

@[simp] theorem principalProj_self (hc : IsDedekindComplete X) (u : X) :
    principalProj hc u u = u := principalProj_fixed hc (mem_principalBand u)

theorem principalProj_kill (hc : IsDedekindComplete X) {u x : X} (h : DisjointVec x u) :
    principalProj hc u x = 0 := by
  apply bandProj_kill
  have hx : x ∈ disjointComplement ({u} : Set X) := by
    intro y hy
    rwa [Set.mem_singleton_iff.mp hy]
  exact fun y hy => (hy x hx).symm

theorem principalProj_zero_iff (hc : IsDedekindComplete X) (u x : X) :
    principalProj hc u x = 0 ↔ DisjointVec x u :=
  ⟨fun h => ((principalProj_is hc u).disjoint (principalProj_self hc u) h).symm,
    principalProj_kill hc⟩

theorem principalProj_nested (hc : IsDedekindComplete X) {u v : X}
    (h : |u| ≤ |v|) (x : X) :
    principalProj hc v (principalProj hc u x) = principalProj hc u x :=
  principalProj_fixed hc (principalBand_mono hc h (principalProj_mem hc _ _))

theorem principalProj_nested_pos (hc : IsDedekindComplete X) {u v : X}
    (hu : 0 ≤ u) (h : u ≤ v) (x : X) :
    principalProj hc v (principalProj hc u x) = principalProj hc u x :=
  principalProj_nested hc ((abs_of_nonneg hu).le.trans (h.trans (le_abs_self _))) x

omit [NormedSpace ℝ X] [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem parts_disjoint (x : X) : DisjointVec x⁺ x⁻ :=
  (DisjointVec.of_nonneg (posPart_nonneg _) (negPart_nonneg _)).mpr
    (posPart_inf_negPart_eq_zero _)

@[simp] theorem principalProj_posPart (hc : IsDedekindComplete X) (x : X) :
    principalProj hc x⁺ x = x⁺ := by
  conv_lhs => rhs; rw [← posPart_sub_negPart x]
  rw [map_sub, principalProj_self, principalProj_kill hc (parts_disjoint x).symm, sub_zero]

@[simp] theorem principalProj_negPart (hc : IsDedekindComplete X) (x : X) :
    principalProj hc x⁻ x = -x⁻ := by
  conv_lhs => rhs; rw [← posPart_sub_negPart x]
  rw [map_sub, principalProj_self, principalProj_kill hc (parts_disjoint x), zero_sub]

omit [PosSMulMono ℝ X] in
/-- A fixed positive vector whose natural multiples are bounded vanishes. -/
theorem zero_of_nsmul_bounded {d x : X} (hd : 0 ≤ d) (h : ∀ n : ℕ, n • d ≤ x) :
    d = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (‖x‖ / ‖d‖)
  have he : ‖n • d‖ ≤ ‖x‖ :=
    norm_le_norm_of_abs_le_abs ((abs_of_nonneg (nsmul_nonneg hd n)).le.trans
      ((h n).trans (le_abs_self _)))
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  exact ((div_lt_iff₀ hp).mp hn').not_ge he

/-- Truncations by the positive generator increase to the band projection.
The supremum is an order supremum, with no assumption on order continuity. -/
theorem principalProj_isLUB (hc : IsDedekindComplete X) {x u : X} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    IsLUB (Set.range (fun n : ℕ => x ⊓ n • u)) (principalProj hc u x) := by
  let t (n : ℕ) := x ⊓ n • u
  have hpos (n : ℕ) : 0 ≤ t n := le_inf hx (nsmul_nonneg hu n)
  have hupper : x ∈ upperBounds (Set.range t) := by
    rintro _ ⟨n, rfl⟩
    exact inf_le_left
  obtain ⟨z, hz⟩ := hc (Set.range t) (Set.range_nonempty _) ⟨_, hupper⟩
  have hzle : z ≤ x := hz.2 hupper
  have hzmem : z ∈ principalBand u := by
    have huB : u ∈ principalBand u := mem_principalBand u
    have hB : IsBand (principalBand u) := bandGenerated_band _
    apply hB.closed (Set.range t) (Set.range_nonempty _) _ _ _ hz
    · rintro _ ⟨n, rfl⟩
      exact hB.ideal.nonneg_mem ((principalBand u).nsmul_mem huB n) (hpos n) inf_le_right
    · rintro _ ⟨n, rfl⟩
      exact hpos n
  let d := (x-z) ⊓ u
  have hd : 0 ≤ d := le_inf (sub_nonneg.mpr hzle) hu
  have hinc (n : ℕ) : t n + d ≤ t (n+1) := by
    apply le_inf
    · have hdz : d ≤ x-z := inf_le_left
      exact (add_le_add_left (hz.1 (mem_range_self n)) _).trans (le_sub_iff_add_le'.mp hdz)
    rw [succ_nsmul]
    exact add_le_add inf_le_right inf_le_right
  have hb (n : ℕ) : n • d ≤ t n := by
    induction n with
    | zero => rw [zero_smul]; exact hpos 0
    | succ n ih =>
      rw [succ_nsmul]
      exact (add_le_add_left ih d).trans (hinc n)
  have hd0 : d = 0 := zero_of_nsmul_bounded hd fun n => (hb n).trans inf_le_left
  have he := principalProj_kill hc
    ((DisjointVec.of_nonneg (sub_nonneg.mpr hzle) hu).mpr hd0)
  rw [map_sub, principalProj_fixed hc hzmem] at he
  rw [sub_eq_zero.mp he]
  exact hz

end BL
