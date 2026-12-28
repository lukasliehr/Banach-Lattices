import Lean_Code.Preduals.Coloring.Walk

/-!
# Recording large heights on finite walks

Only three parameters of a height pattern are needed. We retain the total
length, the position of the first large height, and an upper bound on the
small heights. The smallest large height is free to vary.
-/

open Cardinal Order Set
noncomputable section
namespace BL.A3.Walks

abbrev Shape (U : Type) := U × ℕ × ℕ

variable {K U : Type} [LinearOrder U]

def Hit (H : K → U) (w : List K) (i : U) : Prop := ∃ x ∈ w, H x = i

def Mark (H : K → U) (w : List K) (p : Shape U) (i : U) : Prop :=
  w.length = p.2.1 ∧ Hit H w i ∧
  (∀ x ∈ w, H x < i → H x ≤ p.1) ∧
  ∃ (s : List K) (y : K) (t : List K),
    w = s ++ y :: t ∧ s.length = p.2.2 ∧
    (∀ x ∈ s, H x ≤ p.1) ∧ i ≤ H y

theorem finite_bound {X : Type} {s : Finset X} (f : X → U)
    {z : U} (hz : ∃ a, a < z) (h : ∀ x ∈ s, f x < z) :
    ∃ b < z, ∀ x ∈ s, f x ≤ b := by
  rcases s.eq_empty_or_nonempty with h0 | hn
  · obtain ⟨b,hb⟩ := hz
    exact ⟨b,hb,by simp [h0]⟩
  obtain ⟨x,hx,hmax⟩ := s.exists_max_image f hn
  exact ⟨f x,h _ hx,hmax⟩

theorem list_bound [Nonempty U] (H : K → U) (w : List K) :
    ∃ b, ∀ x ∈ w, H x ≤ b := by
  classical
  rcases w.toFinset.eq_empty_or_nonempty with h | h
  · exact ⟨Classical.arbitrary U,fun x hx =>
      (Finset.notMem_empty x (h ▸ List.mem_toFinset.mpr hx)).elim⟩
  obtain ⟨x,hx,hm⟩ := w.toFinset.exists_max_image H h
  exact ⟨H x,fun y hy => hm y (List.mem_toFinset.mpr hy)⟩

private theorem split_high {H : K → U} {i : U} {w : List K} (h : Hit H w i) :
    ∃ (s : List K) (y : K) (t : List K),
      w = s ++ y :: t ∧ (∀ x ∈ s, H x < i) ∧ i ≤ H y := by
  induction w with
  | nil => simp [Hit] at h
  | cons x w ih =>
    rcases lt_or_ge (H x) i with hx | hx
    · have h' : Hit H w i := by
        obtain ⟨y,hy,he⟩ := h
        exact ⟨y,(List.mem_cons.mp hy).resolve_left (by rintro rfl; exact hx.ne he),he⟩
      obtain ⟨s,y,t,hs,hsmall,hbig⟩ := ih h'
      refine ⟨x::s,y,t,by rw [hs,List.cons_append],?_,hbig⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hsmall _ hz
    · exact ⟨[],x,w,rfl,by simp,hx⟩

variable [WellFoundedLT U] [Tall U]

theorem shape_card (U : Type) [LinearOrder U] [WellFoundedLT U] [Tall U] :
    #(Shape U) = #U := by
  simp only [Shape,mk_prod,lift_id,mk_nat]
  rw [Cardinal.mul_eq_self le_rfl, Cardinal.mul_eq_left (Tall.unc.le) (Tall.unc.le) aleph0_ne_zero]

/-- Every stationary family of lists containing the indexing height
admits one shape with arbitrarily high realizations. -/
theorem extract (H : K → U) {S : Set U} (hs : IsStationary S)
    (R : List K → Prop) (h : ∀ i ∈ S, ∃ w, R w ∧ Hit H w i) :
    ∃ p : Shape U, ∀ c : U, ∃ i ∈ S, c < i ∧ ∃ w, R w ∧ Mark H w p i := by
  classical
  let a := Classical.arbitrary U
  have ha := station_inter hs (club_tail a)
  have pick (i : U) (hi : i ∈ S ∩ Ioi a) :
      ∃ b < i, ∃ d : ℕ × ℕ, ∃ w, R w ∧ Mark H w (b,d) i := by
    obtain ⟨w,hw,hwi⟩ := h i hi.1
    let low := w.toFinset.filter fun x => H x < i
    obtain ⟨b,hb,hb'⟩ := finite_bound (s := low) H
      (show ∃ x, x < i from ⟨a,hi.2⟩) (fun _ hx => (Finset.mem_filter.mp hx).2)
    have small (x : K) (hx : x ∈ w) (hxi : H x < i) : H x ≤ b :=
      hb' _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hxi⟩)
    obtain ⟨s,y,t,he,hsmall,hbig⟩ := split_high hwi
    refine ⟨b,hb,(w.length,s.length),w,hw,rfl,hwi,small,s,y,t,he,rfl,?_,hbig⟩
    exact fun x hx => small x (he.symm ▸ List.mem_append_left _ hx) (hsmall x hx)
  obtain ⟨b,hb⟩ := press ha
    (fun i b => ∃ d : ℕ × ℕ, ∃ w, R w ∧ Mark H w (b,d) i) pick
  have hn : #(ℕ × ℕ) < #U := mk_le_aleph0.trans_lt Tall.unc
  obtain ⟨d,hd⟩ := thin hb hn
    (fun i d => ∃ w, R w ∧ Mark H w (b,d) i) (fun i hi => hi.2)
  refine ⟨(b,d),fun c => ?_⟩
  obtain ⟨i,hi,hci⟩ := higher (station_cof hd) c
  exact ⟨i,hi.1.1.1,hci,hi.2⟩

end BL.A3.Walks
