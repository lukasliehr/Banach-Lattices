import Lean_Code.Preduals.Coloring.Stationary

/-! # Stationary fibers at successors -/

open Cardinal Order Set
noncomputable section

namespace BL.A3.Walks

variable {K : Type} [LinearOrder K] [WellFoundedLT K] [Tall K]

/-- At the successor of B a stationary set can be split into as many
stationary sets as there are points of K. -/
theorem fibers {B J : Type} [Nonempty J] (hK : #K = succ #B) (hj : #J ≤ #K)
    {s : Set K} (hs : IsStationary s) :
    ∃ d : K → J, ∀ j, IsStationary {x | x ∈ s ∧ d x = j} := by
  classical
  have hb : #B < #K := (lt_succ _).trans_eq hK.symm
  have emb (x : K) : Nonempty (Iio x ↪ B) :=
    (Order.lt_succ_iff.mp ((small_prefix x).trans_eq hK) : #(Iio x) ≤ #B)
  let f (x : K) := (emb x).some
  have hn (a : K) : ∃ b : B, IsStationary {x | x ∈ s ∧ ∃ h : a < x, f x ⟨a,h⟩ = b} := by
    obtain ⟨b,hb'⟩ := thin (station_inter hs (club_tail a)) hb
      (fun x b => ∃ h : a < x, f x ⟨a,h⟩ = b)
      (fun x hx => ⟨_, hx.2, rfl⟩)
    exact ⟨b, hb'.mono fun _ h => ⟨h.1.1,h.2⟩⟩
  choose r hr using hn
  obtain ⟨b,hb'⟩ := thin (IsStationary.univ (α := K)) hb
    (fun x b => r x = b) (fun _ _ => ⟨_,rfl⟩)
  let T := {x : K | x ∈ Set.univ ∧ r x = b}
  have hcard : #J ≤ #T := hj.trans
    ((cof_eq_cardinalMk (α := K)).symm.le.trans (cof_le (station_cof hb')))
  obtain ⟨g⟩ := hcard
  let R (x : K) (j : J) := ∃ h : (g j).val < x, f x ⟨(g j).val,h⟩ = b
  let d (x : K) := if h : ∃ j, R x j then h.choose else Classical.arbitrary J
  refine ⟨d, ?_⟩
  intro j
  have ht := hr (g j).val
  rw [(g j).property.2] at ht
  apply ht.mono
  rintro x ⟨hx, hR⟩
  have h : ∃ j, R x j := ⟨j,hR⟩
  refine ⟨hx, ?_⟩
  unfold d
  rw [dif_pos h]
  obtain ⟨h₁,hf₁⟩ := h.choose_spec
  obtain ⟨h₂,hf₂⟩ := hR
  apply g.injective
  apply Subtype.ext
  exact congrArg (fun z : Iio x => z.val) ((f x).injective (hf₁.trans hf₂.symm))

def Points (L : Type) (K : Type) [LinearOrder K] := {z : K | cof (Iio z) = #L}

theorem stationary_points (L : Type) [LinearOrder L] [WellFoundedLT L] [Tall L]
    (hl : #L < #K) : IsStationary (Points L K) := by
  intro s hs
  have htype : Ordinal.type (α := L) (· < ·) ≤ Ordinal.type (α := K) (· < ·) :=
    by rw [← ord_cardinalMk, ← ord_cardinalMk]; exact Cardinal.ord_le_ord.mpr hl.le
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp htype
  let f (l : L) : K := (Order.enum s hs.isCofinal (e l)).val
  have hf : StrictMono f := fun _ _ h => (Order.enum s hs.isCofinal).strictMono (e.map_rel_iff.mpr h)
  obtain ⟨z,hz⟩ := lub_range hl f
  have lt (l : L) : f l < z := by
    obtain ⟨m,hm⟩ := exists_gt l
    exact (hf hm).trans_le (hz.1 (mem_range_self _))
  let g (l : L) : Iio z := ⟨f l,lt l⟩
  have hg : StrictMono g := fun _ _ h => hf h
  have hco : IsCofinal (range g) := by
    intro x
    obtain ⟨_,⟨l,rfl⟩,hxl,_⟩ := hz.exists_between x.property
    exact ⟨g l,mem_range_self _,hxl.le⟩
  exact ⟨z,(cof_congr_of_strictMono hg hco).symm.trans cof_eq_cardinalMk,
    hs.isLUB_mem (by rintro _ ⟨l,rfl⟩; exact (Order.enum s hs.isCofinal (e l)).property)
      (range_nonempty f) hz⟩

omit [WellFoundedLT K] [Tall K] in
theorem below {z : K} {s : Set K} (h : #s < cof (Iio z)) (hs : s ⊆ Iio z) :
    ∃ a < z, ∀ x ∈ s, x < a := by
  obtain ⟨a,ha⟩ := bound_map h (Set.inclusion hs)
  exact ⟨a,a.property,fun x hx => ha ⟨x,hx⟩⟩

variable {L : Type} [LinearOrder L] [WellFoundedLT L] [Tall L]

omit [WellFoundedLT K] [Tall K] in
theorem point_nonempty {z : K} (hz : z ∈ Points L K) : Nonempty (Iio z) :=
  cof_ne_zero_iff.mp ((show cof (Iio z) = #L from hz).trans_ne
    (aleph0_pos.trans (Tall.unc (K := L))).ne')

omit [WellFoundedLT K] [Tall K] in
theorem point_more {z : K} (hz : z ∈ Points L K) (a : K) (ha : a < z) :
    ∃ b, a < b ∧ b < z := by
  let _ := point_nonempty hz
  have h : 1 < cof (Iio z) := one_lt_aleph0.trans ((Tall.unc (K := L)).trans_eq
    (show cof (Iio z) = #L from hz).symm)
  have ht := one_lt_cof_iff.mp h
  have _ : NoMaxOrder (Iio z) := (noTopOrder_iff_noMaxOrder _).mp ht
  obtain ⟨b,hb⟩ := exists_gt (⟨a,ha⟩ : Iio z)
  exact ⟨b,hb,b.property⟩

omit [WellFoundedLT K] [Tall K] in
theorem local_choice {z : K} (hz : z ∈ Points L K) {J : Type} (hj : #J < #L)
    (p : K → J → Prop) (h : ∀ a < z, ∃ j, p a j) :
    ∃ j, ∀ a < z, ∃ b, a < b ∧ b < z ∧ p b j := by
  have h' : #J < cof (Iio z) := hj.trans_eq (show cof (Iio z) = #L from hz).symm
  obtain ⟨j,hj'⟩ := cofinal_choice h' (fun b j => p b.val j) fun b => h _ b.property
  refine ⟨j,fun a ha => ?_⟩
  obtain ⟨b,hab,hbz⟩ := point_more hz a ha
  obtain ⟨c,hc,hbc⟩ := hj' ⟨b,hbz⟩
  exact ⟨c,hab.trans_le hbc,c.property,hc⟩

end BL.A3.Walks
