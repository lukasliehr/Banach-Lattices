import Mathlib

/-! # Closed unbounded sets, pressing down and stationary splitting -/

open Set Cardinal Order
noncomputable section

namespace BL.A3.Walks

/-- An uncountable regular initial ordinal, represented by a small type. -/
class Tall (K : Type) [LinearOrder K] [WellFoundedLT K] extends
    IsRegularCardinalOrder K, NoMaxOrder K where
  unc : ℵ₀ < #K

theorem tall_ord {κ : Cardinal.{0}} (hr : κ.IsRegular) (hκ : ℵ₀ < κ) :
    Tall κ.ord.ToType where
  type_lt_le_ord_cof := by rw [Ordinal.cof_toType, hr.cof_ord, Ordinal.type_toType]
  toNoMaxOrder := Cardinal.noMaxOrder hκ.le
  unc := hκ.trans_eq (mk_ord_toType _).symm

variable {K : Type} [LinearOrder K] [WellFoundedLT K] [Tall K]

instance (priority := low) tall_nonempty : Nonempty K :=
  Cardinal.mk_ne_zero_iff.mp (aleph0_pos.trans (Tall.unc (K := K))).ne'

theorem uncount (K : Type) [LinearOrder K] [WellFoundedLT K] [Tall K] :
    ℵ₀ < cof K := by rw [cof_eq_cardinalMk]; exact Tall.unc

theorem higher {s : Set K} (h : IsCofinal s) (a : K) : ∃ b ∈ s, a < b := by
  obtain ⟨x,hx⟩ := exists_gt a
  obtain ⟨b,hb,hxb⟩ := h x
  exact ⟨b,hb,hx.trans_le hxb⟩

theorem club_tail (a : K) : IsClub (Ioi a) := by
  constructor
  · intro s hs hne _ z hz
    obtain ⟨x,hx⟩ := hne
    exact (show a < x from hs hx).trans_le (hz.1 hx)
  · intro x
    obtain ⟨y,hy⟩ := exists_gt (max a x)
    exact ⟨y, (le_max_left _ _).trans_lt hy, (le_max_right _ _).trans hy.le⟩

theorem station_inter {s t : Set K} (h : IsStationary s) (ht : IsClub t) :
    IsStationary (s ∩ t) := by
  intro u hu
  obtain ⟨x,hx,htx,hux⟩ := h (ht.inter (uncount K).ne' hu)
  exact ⟨x, ⟨hx,htx⟩, hux⟩

theorem station_cof {s : Set K} (h : IsStationary s) : IsCofinal s := by
  intro a
  obtain ⟨x,hx,hxa⟩ := h (club_tail a)
  exact ⟨x,hx,le_of_lt hxa⟩

theorem thin {s : Set K} (h : IsStationary s) {I : Type} (hi : #I < #K)
    (p : K → I → Prop) (hp : ∀ x ∈ s, ∃ i, p x i) :
    ∃ i, IsStationary {x | x ∈ s ∧ p x i} := by
  have hh : IsStationary (⋃ i, {x | x ∈ s ∧ p x i}) := by
    refine h.mono ?_
    intro x hx
    obtain ⟨i,hi⟩ := hp x hx
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  exact (isStationary_iUnion_iff (uncount K).ne' (by simpa using hi)).mp hh

theorem small_clubs {I : Type} (hi : #I < #K) {C : I → Set K}
    (hc : ∀ i, IsClub (C i)) : IsClub (⋂ i, C i) :=
  IsClub.iInter (uncount K).ne' (by simpa using hi) hc

/-- Small sets are bounded strictly below the top of a well-order. -/
theorem bound {X : Type} [LinearOrder X] {s : Set X} (h : #s < cof X) :
    ∃ x : X, ∀ y ∈ s, y < x :=
  not_isCofinal_iff.mp fun hc => h.not_ge (cof_le hc)

theorem bound_map {X I : Type} [LinearOrder X] (h : #I < cof X) (f : I → X) :
    ∃ x, ∀ i, f i < x := by
  obtain ⟨x,hx⟩ := bound ((mk_range_le (f := f)).trans_lt h)
  exact ⟨x,fun i => hx _ (mem_range_self _)⟩

theorem cofinal_choice {X I : Type} [LinearOrder X] (hi : #I < cof X)
    (p : X → I → Prop) (hp : ∀ x, ∃ i, p x i) :
    ∃ i, IsCofinal {x | p x i} := by
  by_contra! h
  choose b hb using fun i => not_isCofinal_iff.mp (h i)
  obtain ⟨x,hx⟩ := bound_map hi b
  obtain ⟨i,hi⟩ := hp x
  exact (hb i x hi).not_ge (hx i).le

theorem small_prefix (x : K) : #(Iio x) < #K := Cardinal.mk_Iio_lt x ord_cardinalMk

theorem lub_range {I : Type} [Nonempty I] (h : #I < #K) (f : I → K) :
    ∃ z, IsLUB (range f) z := by
  have hb : BddAbove (range f) := by
    obtain ⟨x,hx⟩ := bound_map (X := K) (by rwa [cof_eq_cardinalMk]) f
    exact ⟨x, by rintro _ ⟨i,rfl⟩; exact (hx i).le⟩
  obtain ⟨z,hz,hmin⟩ := wellFounded_lt.has_min (upperBounds (range f)) hb
  exact ⟨z,hz,fun y hy => le_of_not_gt (hmin y hy)⟩

/-- Diagonal intersection of a sequence of clubs. -/
theorem diagonal_club (C : K → Set K) (hc : ∀ i, IsClub (C i)) :
    IsClub {z : K | ∀ i < z, z ∈ C i} := by
  have step (x : K) : ∃ y > x, ∀ i < x, y ∈ C i := by
    have hh := small_clubs (small_prefix x) (C := fun i : Iio x => C i) (fun _ => hc _)
    obtain ⟨y,hy,hxy⟩ := higher hh.isCofinal x
    exact ⟨y,hxy,fun i hi => mem_iInter.mp hy ⟨i,hi⟩⟩
  choose f hf hg using step
  constructor
  · intro s hs _ _ z hz i hiz
    obtain ⟨x,hxs,hix,_⟩ := hz.exists_between hiz
    have ht : s ∩ Ioi i ⊆ C i := fun y hy => hs hy.1 i hy.2
    refine (hc i).isLUB_mem ht ⟨x,hxs,hix⟩ (hz.of_isCofinalFor inter_subset_left ?_)
    intro y hy
    rcases le_total y x with h | h
    · exact ⟨x,⟨hxs,hix⟩,h⟩
    · exact ⟨y,⟨hy,hix.trans_le h⟩,le_rfl⟩
  · intro a
    let u : ℕ → K := Nat.rec a (fun _ x => f x)
    have hu : StrictMono u := strictMono_nat_of_lt_succ fun n => hf _
    obtain ⟨z,hz⟩ := lub_range (by rw [mk_nat]; exact Tall.unc) u
    refine ⟨z, ?_, hz.1 (mem_range_self 0)⟩
    intro i hi
    obtain ⟨_,⟨n,rfl⟩,hin,_⟩ := hz.exists_between hi
    let t := range u ∩ C i
    have hmem (m : ℕ) (hm : n ≤ m) : u (m+1) ∈ t :=
      ⟨mem_range_self (m+1), hg (u m) _ (hin.trans_le (hu.monotone hm))⟩
    refine (hc i).isLUB_mem (t := t) inter_subset_right ⟨_, hmem n le_rfl⟩
      (hz.of_isCofinalFor inter_subset_left ?_)
    rintro _ ⟨m,rfl⟩
    exact ⟨_, hmem (max n m) (le_max_left _ _), hu.monotone
      ((le_max_right _ _).trans (Nat.le_succ _))⟩

theorem press {s : Set K} (hs : IsStationary s)
    (p : K → K → Prop) (hp : ∀ x ∈ s, ∃ i < x, p x i) :
    ∃ i, IsStationary {x | x ∈ s ∧ p x i} := by
  by_contra! h
  choose C hc hd using fun i => not_isStationary_iff.mp (h i)
  obtain ⟨x,hx,hxc⟩ := hs (diagonal_club C hc)
  obtain ⟨i,hi,hip⟩ := hp x hx
  exact disjoint_left.mp (hd i) ⟨hx,hip⟩ (hxc _ hi)

/-- Strict accumulation from the left. -/
def Acc (s : Set K) := {z : K | ∀ a < z, ∃ x ∈ s, a < x ∧ x < z}

theorem acc_club {s : Set K} (hs : IsCofinal s) : IsClub (Acc s) := by
  choose f hf hg using higher hs
  constructor
  · intro t ht _ _ z hz a ha
    obtain ⟨y,hy,hay,hyz⟩ := hz.exists_between ha
    obtain ⟨x,hx,hax,hxy⟩ := ht hy a hay
    exact ⟨x,hx,hax,hxy.trans_le hyz⟩
  · have h := diagonal_club (fun x => Ioi (f x)) (fun _ => club_tail _)
    apply h.isCofinal.mono
    exact fun z hz a ha => ⟨_,hf a,hg a,hz a ha⟩

theorem closure_club (f : K → K) : IsClub {z | ∀ i < z, f i < z} :=
  diagonal_club (fun i => Ioi (f i)) (fun _ => club_tail _)

end BL.A3.Walks
