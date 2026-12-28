import Lean_Code.Preduals.Coloring.Patterns

/-! # Bounds for the walks at the two ends of a finite block -/

open Cardinal Order Set
noncomputable section
namespace BL.A3.Walks

abbrev Cap (U : Type) := U × ℕ

variable {K L U : Type} [LinearOrder K] [WellFoundedLT K] [Tall K]
  [LinearOrder L] [WellFoundedLT L] [Tall L]
  [LinearOrder U] [WellFoundedLT U] [Tall U]

def Short (H : K → U) (p : Cap U) (w : List K) : Prop :=
  (∀ x ∈ w, H x ≤ p.1) ∧ w.length ≤ p.2

omit [LinearOrder K] [WellFoundedLT K] [Tall K] in
theorem finite_cap (H : K → U) (s : Finset K) (f : K → List K) :
    ∃ p, ∀ x ∈ s, Short H p (f x) := by
  choose b hb using fun x => list_bound H (f x)
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨(Classical.arbitrary U,0),by simp [h]⟩
  obtain ⟨y,hy,hy'⟩ := s.exists_max_image b h
  obtain ⟨z,hz,hz'⟩ := s.exists_max_image (fun x => (f x).length) h
  exact ⟨(b y,(f z).length),fun x hx =>
    ⟨fun i hi => (hb x i hi).trans (hy' _ hx),hz' _ hx⟩⟩

theorem cap_card (U : Type) [LinearOrder U] [WellFoundedLT U] [Tall U] : #(Cap U) = #U := by
  rw [Cap,mk_prod,lift_id,lift_id,mk_nat]
  exact Cardinal.mul_eq_left Tall.unc.le Tall.unc.le aleph0_ne_zero

theorem finite_above (s : Finset K) : ∃ a : K, ∀ i ∈ s, i < a := by
  obtain ⟨a,ha⟩ := bound ((finset_card_lt_aleph0 s).trans (uncount K))
  exact ⟨a,fun i hi => ha i hi⟩

def LowerEnd (W : Paths K L) (H : K → U) (F : K → Finset K) (z : K) (p : Cap U) : Prop :=
  ∀ a < z, ∃ i : K, ∀ x ∈ F i, a < x ∧ x < z ∧ Short H p (W.walk z x)

def UpperEnd (W : Paths K L) (H : K → U) (F : K → Finset K) (z : K) (p : Cap U) (b : K) : Prop :=
  ∀ x ∈ F z, W.cut x z ≤ b ∧ Short H p (W.walk x z)

theorem lower_end (W : Paths K L) (H : K → U) (F : K → Finset K)
    (hF : ∀ i x, x ∈ F i → i < x) (hu : #U < #L) (hl : #L < #K) :
    ∃ p, IsStationary {z | z ∈ Points L K ∧ LowerEnd W H F z p} := by
  choose f hf using fun i => finite_above (F i)
  have hc := station_inter (stationary_points L hl) (closure_club f)
  have hc' : #(Cap U) < #L := (cap_card U).trans_lt hu
  have aux (z : K) (hz : z ∈ Points L K ∩ {z | ∀ i < z, f i < z}) :
      ∃ p, LowerEnd W H F z p := by
    obtain ⟨p,hp⟩ := local_choice hz.1 hc'
      (fun i p => ∀ x ∈ F i, Short H p (W.walk z x))
      (fun i _ => finite_cap H (F i) (W.walk z))
    refine ⟨p,fun a ha => ?_⟩
    obtain ⟨i,hai,hiz,hp'⟩ := hp a ha
    exact ⟨i,fun x hx => ⟨hai.trans (hF i x hx),(hf i x hx).trans (hz.2 i hiz),hp' x hx⟩⟩
  obtain ⟨p,hp⟩ := thin hc (hc'.trans hl) (LowerEnd W H F) aux
  exact ⟨p,hp.mono fun _ h => ⟨h.1.1,h.2⟩⟩

theorem upper_end (W : Paths K L) (H : K → U) (F : K → Finset K)
    (hF : ∀ i x, x ∈ F i → i < x) (hu : #U < #L) (hl : #L < #K) :
    ∃ p b, IsStationary {z | z ∈ Points L K ∧ UpperEnd W H F z p b} := by
  have pick (z : K) (hz : z ∈ Points L K) : ∃ b < z, ∃ p, UpperEnd W H F z p b := by
    obtain ⟨x⟩ := point_nonempty hz
    obtain ⟨b,hb,hb'⟩ := finite_bound (s := F z) (fun y => W.cut y z)
      (show ∃ a, a < z from ⟨x,x.property⟩) (fun y hy => W.small y z (hF z y hy) hz)
    obtain ⟨p,hp⟩ := finite_cap H (F z) (fun y => W.walk y z)
    exact ⟨b,hb,p,fun y hy => ⟨hb' y hy,hp y hy⟩⟩
  obtain ⟨b,hb⟩ := press (stationary_points L hl) (fun z b => ∃ p, UpperEnd W H F z p b) pick
  obtain ⟨p,hp⟩ := thin hb ((cap_card U).trans_lt (hu.trans hl))
    (fun z p => UpperEnd W H F z p b) (fun z hz => hz.2)
  exact ⟨p,b,hp.mono fun _ h => ⟨h.1.1,h.2⟩⟩

end BL.A3.Walks
