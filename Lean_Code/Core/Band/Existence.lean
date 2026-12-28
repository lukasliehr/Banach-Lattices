import Lean_Code.Core.Band.Projection

/-! # Constructing the projection of a Dedekind complete band -/

open Set
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
variable {S : Submodule ℝ X}

/-- The largest positive element of the band below a positive vector
has remainder disjoint from the entire band. -/
theorem IsBand.positive_split (hS : IsBand S) (hc : IsDedekindComplete X)
    {x : X} (hx : 0 ≤ x) :
    ∃ b ∈ S, 0 ≤ b ∧ b ≤ x ∧ x - b ∈ disjointComplement (S : Set X) := by
  let t := {y : X | y ∈ S ∧ 0 ≤ y ∧ y ≤ x}
  have hn : t.Nonempty := ⟨0, S.zero_mem, le_rfl, hx⟩
  have hu : x ∈ upperBounds t := fun _ h => h.2.2
  obtain ⟨b, hb⟩ := hc t hn ⟨x, hu⟩
  have hm : b ∈ S := hS.closed t hn (fun _ h => h.1) (fun _ h => h.2.1) b hb
  have hp : 0 ≤ b := hb.1 ⟨S.zero_mem, le_rfl, hx⟩
  have hbx : b ≤ x := hb.2 hu
  refine ⟨b, hm, hp, hbx, ?_⟩
  intro y hy
  let d := (x-b) ⊓ |y|
  have hd : 0 ≤ d := le_inf (sub_nonneg.mpr hbx) (abs_nonneg _)
  have he : d ∈ S := hS.ideal.nonneg_mem (hS.ideal.abs_mem hy) hd inf_le_right
  have hle : b + d ≤ x := le_sub_iff_add_le'.mp inf_le_left
  have hmax : b + d ≤ b := hb.1 ⟨S.add_mem hm he, add_nonneg hp hd, hle⟩
  have hz : d ≤ 0 := le_of_add_le_add_left (hmax.trans_eq (add_zero b).symm)
  rw [DisjointVec, abs_of_nonneg (sub_nonneg.mpr hbx)]
  exact le_antisymm hz hd

theorem IsBand.split (hS : IsBand S) (hc : IsDedekindComplete X) (x : X) :
    ∃ b ∈ S, x-b ∈ disjointComplement (S : Set X) := by
  obtain ⟨u, hu, _, _, hr⟩ := hS.positive_split hc (posPart_nonneg x)
  obtain ⟨v, hv, _, _, hs⟩ := hS.positive_split hc (negPart_nonneg x)
  refine ⟨u-v, S.sub_mem hu hv, ?_⟩
  have he : x - (u-v) = (x⁺ - u) - (x⁻ - v) := by
    rw [sub_sub_sub_comm, posPart_sub_negPart]
  rw [he]
  exact (disjointComplement (S : Set X)).sub_mem hr hs

theorem band_split_unique {x b c : X} (hb : b ∈ S) (hr : x-b ∈ disjointComplement (S : Set X))
    (hc : c ∈ S) (hs : x-c ∈ disjointComplement (S : Set X)) : b = c := by
  have h : b-c ∈ disjointComplement (S : Set X) := by
    rw [show b-c = (x-c) - (x-b) by abel]
    exact (disjointComplement (S : Set X)).sub_mem hs hr
  exact sub_eq_zero.mp (h _ (S.sub_mem hb hc)).eq_zero

/-- Under order completeness, the double disjoint complement is the
smallest band containing the indicated set. -/
theorem bandGenerated_le (hc : IsDedekindComplete X) {s : Set X}
    (hS : IsBand S) (hs : s ⊆ S) : bandGenerated s ≤ S := by
  intro x hx
  obtain ⟨b, hb, hr⟩ := hS.split hc x
  have hd : x-b ∈ disjointComplement s := fun y hy => hr y (hs hy)
  have hu : DisjointVec x (x-b) := hx _ hd
  have hv : DisjointVec (-b) (x-b) := (hr _ hb).symm.mono_left (abs_neg _).le
  have hz : x-b = 0 := by
    have he := hu.add_left hv
    rw [← sub_eq_add_neg] at he
    exact he.eq_zero
  exact (sub_eq_zero.mp hz).symm ▸ hb

theorem IsBand.eq_double (hS : IsBand S) (hc : IsDedekindComplete X) :
    bandGenerated (S : Set X) = S :=
  le_antisymm (bandGenerated_le hc hS (Set.Subset.refl _)) (subset_bandGenerated _)

variable [HasSolidNorm X]

/-- Every band has a canonical contraction given by the unique splitting
into the band and its disjoint complement. -/
theorem IsBand.exists_projection (hS : IsBand S) (hc : IsDedekindComplete X) :
    ∃ P : X →L[ℝ] X, IsBandProjection P ∧
      ∀ x, P x ∈ S ∧ x - P x ∈ disjointComplement (S : Set X) := by
  choose p hp hr using hS.split hc
  let C := disjointComplement (S : Set X)
  let L : X →ₗ[ℝ] X := {
    toFun := p
    map_add' := by
      intro x y
      apply band_split_unique (hp _) (hr _) (S.add_mem (hp x) (hp y))
      rw [add_sub_add_comm]
      exact C.add_mem (hr x) (hr y)
    map_smul' := by
      intro r x
      apply band_split_unique (hp _) (hr _) (S.smul_mem r (hp x))
      rw [← smul_sub]
      exact C.smul_mem _ (hr x) }
  have hpos (x : X) (hx : 0 ≤ x) : 0 ≤ L x ∧ L x ≤ x := by
    obtain ⟨b, hb, hb₀, hbx, hs⟩ := hS.positive_split hc hx
    have h : L x = b := band_split_unique (hp x) (hr x) hb hs
    rw [h]
    exact ⟨hb₀, hbx⟩
  have hm : Monotone L := by
    intro x y h
    simpa only [map_sub, sub_nonneg] using (hpos _ (sub_nonneg.mpr h)).1
  have hbound (x : X) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply norm_le_norm_of_abs_le_abs
    apply le_trans _ (hpos _ (abs_nonneg x)).2
    exact abs_le'.mpr ⟨hm (le_abs_self _), by rw [← map_neg]; exact hm (neg_le_abs _)⟩
  refine ⟨L.mkContinuous 1 hbound, ⟨fun x hx => (hpos x hx).1, fun x hx => (hpos x hx).2,
    ?_⟩, fun x => ⟨hp x, hr x⟩⟩
  intro x
  change p (p x) = p x
  exact band_split_unique (hp (p x)) (hr (p x)) (hp x) (by rw [sub_self]; exact C.zero_mem)

def bandProj (hc : IsDedekindComplete X) (hS : IsBand S) : X →L[ℝ] X :=
  (hS.exists_projection hc).choose

theorem bandProj_is (hc : IsDedekindComplete X) (hS : IsBand S) :
    IsBandProjection (bandProj hc hS) := (hS.exists_projection hc).choose_spec.1

theorem bandProj_mem (hc : IsDedekindComplete X) (hS : IsBand S) (x : X) :
    bandProj hc hS x ∈ S := ((hS.exists_projection hc).choose_spec.2 x).1

theorem bandProj_residual (hc : IsDedekindComplete X) (hS : IsBand S) (x : X) :
    x - bandProj hc hS x ∈ disjointComplement (S : Set X) :=
  ((hS.exists_projection hc).choose_spec.2 x).2

theorem bandProj_fixed (hc : IsDedekindComplete X) (hS : IsBand S) {x : X} (hx : x ∈ S) :
    bandProj hc hS x = x :=
  band_split_unique (bandProj_mem hc hS x) (bandProj_residual hc hS x) hx
    (by rw [sub_self]; exact Submodule.zero_mem _)

theorem bandProj_kill (hc : IsDedekindComplete X) (hS : IsBand S) {x : X}
    (hx : x ∈ disjointComplement (S : Set X)) : bandProj hc hS x = 0 :=
  band_split_unique (bandProj_mem hc hS x) (bandProj_residual hc hS x) S.zero_mem
    (by simpa only [sub_zero])

theorem bandProj_range (hc : IsDedekindComplete X) (hS : IsBand S) :
    bandRange (bandProj hc hS) = S := by
  ext x
  rw [(bandProj_is hc hS).mem_range_iff]
  exact ⟨fun h => h ▸ bandProj_mem hc hS x, bandProj_fixed hc hS⟩

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem IsBandProjection.unique {P Q : X →L[ℝ] X} (hP : IsBandProjection P)
    (hQ : IsBandProjection Q) (h : bandRange P = bandRange Q) : P = Q := by
  ext x
  have h₁ := (hP.mem_range_iff _).mp (h.ge (hQ.mem_range x))
  have h₂ := (hQ.mem_range_iff _).mp (h.le (hP.mem_range x))
  exact h₂.symm.trans ((hQ.commute hP x).trans h₁)

theorem IsBand.isClosed (hS : IsBand S) (hc : IsDedekindComplete X) :
    IsClosed (S : Set X) := by
  rw [← bandProj_range hc hS]
  exact (bandProj_is hc hS).range_closed

end BL
