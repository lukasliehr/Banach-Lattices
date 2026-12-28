import Lean_Code.Preduals.Coloring.Patterns

/-! # Selecting patterned walks on both sides of an ordinal -/

open Cardinal Order Set
noncomputable section
namespace BL.A3.Walks

variable {K L U : Type} [LinearOrder K] [WellFoundedLT K] [Tall K]
  [LinearOrder L] [WellFoundedLT L] [Tall L]
  [LinearOrder U] [WellFoundedLT U] [Tall U]

def Down (W : Paths K L) (H : K → U) (T : Set K) (z : K) (p : Shape U) : Prop :=
  ∀ a < z, ∀ c : U, ∃ x ∈ T, a < x ∧ x < z ∧ ∃ i > c, Mark H (W.walk z x) p i

def Up (W : Paths K L) (H : K → U) (r : U → ℕ) (T : Set K) (j : ℕ)
    (z : K) (p : Shape U) (a : K) : Prop :=
  ∀ c : U, ∃ x ∈ T, z < x ∧ W.cut x z ≤ a ∧
    ∃ i > c, r i = j ∧ Mark H (W.walk x z) p i

theorem lower (W : Paths K L) (H : K → U)
    (hh : ∀ i, IsStationary {x | x ∈ Points L K ∧ H x = i})
    (hu : #U < #L) (hl : #L < #K)
    {T S : Set K} (ht : IsCofinal T) (hs : IsStationary S) (hsub : S ⊆ Points L K) :
    ∃ p, IsStationary {z | z ∈ S ∧ Down W H T z p} := by
  let C (i : U) := Acc ({x | x ∈ Points L K ∧ H x = i} ∩ Acc T)
  have hc : IsClub (⋂ i, C i) := small_clubs (hu.trans hl)
    (fun i => acc_club (station_cof (station_inter (hh i) (acc_club ht))))
  have hshape := (shape_card U).trans_lt hu
  have aux (z : K) (hz : z ∈ S ∩ ⋂ i, C i) : ∃ p, Down W H T z p := by
    let R (a : K) (w : List K) := ∃ x ∈ T, a < x ∧ x < z ∧ W.walk z x = w
    let P (a : K) (p : Shape U) := ∀ c : U, ∃ i ∈ (Set.univ : Set U),
      c < i ∧ ∃ w, R a w ∧ Mark H w p i
    have pick (a : K) (ha : a < z) : ∃ p, P a p := by
      apply extract H IsStationary.univ (R a)
      intro i _
      obtain ⟨y,⟨⟨hy,hyi⟩,hyt⟩,hay,hyz⟩ := mem_iInter.mp hz.2 i a ha
      obtain ⟨x,hx,hx',hxy⟩ := hyt _ (max_lt hay (W.small z y hyz hy))
      obtain ⟨hax,hcut⟩ := max_lt_iff.mp hx'
      refine ⟨W.walk z x, ⟨x,hx,hax,hxy.trans hyz,rfl⟩,y,?_,hyi⟩
      obtain ⟨w,hw⟩ := W.head y x hxy
      rw [W.cat z y x hyz hy hcut hxy,hw]
      simp
    obtain ⟨p,hp⟩ := local_choice (hsub hz.1) hshape P pick
    refine ⟨p,?_⟩
    intro a ha c
    obtain ⟨b,hab,_,hb⟩ := hp a ha
    obtain ⟨i,_,hci,_,⟨x,hx,hbx,hxz,rfl⟩,hm⟩ := hb c
    exact ⟨x,hx,hab.trans hbx,hxz,i,hci,hm⟩
  obtain ⟨p,hp⟩ := thin (station_inter hs hc) (hshape.trans hl) (Down W H T) aux
  exact ⟨p,hp.mono fun _ h => ⟨h.1.1,h.2⟩⟩

omit [LinearOrder L] [WellFoundedLT L] [Tall L] [LinearOrder U] [WellFoundedLT U] [Tall U] in
private theorem high_hit (W : Paths K L) (H : K → U)
    (hh : ∀ i, IsStationary {x | x ∈ Points L K ∧ H x = i})
    (hu : #U < #K) {T : Set K} (ht : IsCofinal T) :
    ∃ a : K, ∀ z > a, ∀ i : U, ∃ x ∈ T, z < x ∧ Hit H (W.walk x z) i := by
  let R (z : K) (i : U) := ∃ x ∈ T, z < x ∧ Hit H (W.walk x z) i
  have small (i : U) : ¬ IsCofinal {z | ¬ R z i} := by
    intro h
    obtain ⟨y,⟨hy,hyi⟩,hacc⟩ := hh i (acc_club h)
    obtain ⟨x,hx,hyx⟩ := higher ht y
    obtain ⟨z,hz,hcut,hzy⟩ := hacc _ (W.small x y hyx hy)
    refine hz ⟨x,hx,hzy.trans hyx,y,?_,hyi⟩
    obtain ⟨w,hw⟩ := W.head y z hzy
    rw [W.cat x y z hyx hy hcut hzy,hw]
    simp
  choose b hb using fun i => not_isCofinal_iff.mp (small i)
  obtain ⟨a,ha⟩ := bound_map (by rwa [cof_eq_cardinalMk]) b
  refine ⟨a,?_⟩
  intro z hz i
  by_contra hn
  exact (hb i z hn).not_ge ((ha i).trans hz).le

theorem upper (W : Paths K L) (H : K → U) (r : U → ℕ)
    (hh : ∀ i, IsStationary {x | x ∈ Points L K ∧ H x = i})
    (hr : ∀ j, IsStationary {i | r i = j}) (hu : #U < #L) (hl : #L < #K)
    {T : Set K} (ht : IsCofinal T) (j : ℕ) :
    ∃ p a, IsStationary {z | z ∈ Points L K ∧ Up W H r T j z p a} := by
  obtain ⟨b,hb⟩ := high_hit W H hh (hu.trans hl) ht
  have hs := station_inter (stationary_points L hl) (club_tail b)
  have aux (z : K) (hz : z ∈ Points L K ∩ Ioi b) :
      ∃ a < z, ∃ p, Up W H r T j z p a := by
    choose f hf hfz hit using hb z hz.2
    have hcard : #U < cof (Iio z) := hu.trans_eq
      (show cof (Iio z) = #L from hz.1).symm
    obtain ⟨a,ha⟩ := bound_map hcard (fun i => (⟨W.cut (f i) z,
      W.small _ _ (hfz i) hz.1⟩ : Iio z))
    let R (w : List K) := ∃ i, W.walk (f i) z = w
    obtain ⟨p,hp⟩ := extract H (hr j) R
      (fun i _ => ⟨W.walk (f i) z, ⟨i,rfl⟩,hit i⟩)
    refine ⟨a,a.property,p,?_⟩
    intro c
    obtain ⟨i,hri,hci,_,⟨k,rfl⟩,hm⟩ := hp c
    exact ⟨f k,hf k,hfz k,(ha k).le,i,hci,hri,hm⟩
  obtain ⟨a,ha⟩ := press hs (fun z a => ∃ p, Up W H r T j z p a) aux
  obtain ⟨p,hp⟩ := thin ha ((shape_card U).trans_lt (hu.trans hl))
    (fun z p => Up W H r T j z p a) (fun _ hz => hz.2)
  exact ⟨p,a,hp.mono fun _ h => ⟨h.1.1.1,h.2⟩⟩

end BL.A3.Walks
