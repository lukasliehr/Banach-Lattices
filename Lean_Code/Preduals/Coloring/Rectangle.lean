import Lean_Code.Preduals.Coloring.Outer
import Lean_Code.Preduals.Coloring.Sides
import Lean_Code.Preduals.Coloring.Decode

/-! # The constant finite rectangle theorem -/

open Cardinal Order Set
noncomputable section
namespace BL.A3.Walks

/-- Only cofinal availability of finite blocks is needed. Their lengths
can vary. Each block at i must lie strictly above i. -/
def Rectangles {K J : Type} [LinearOrder K] (f : K → K → J) : Prop :=
  ∀ F : K → Finset K, (∀ i x, x ∈ F i → i < x) →
    ∀ j, ∃ a b, ∀ x ∈ F a, ∀ y ∈ F b, x < y ∧ f x y = j

variable {K L U J : Type} [LinearOrder K] [WellFoundedLT K] [Tall K]
  [LinearOrder L] [WellFoundedLT L] [Tall L]
  [LinearOrder U] [WellFoundedLT U] [Tall U]

/-- Arrange six consecutive pieces in every cross walk at once.
Their central four pieces do not depend on the chosen endpoints. -/
theorem rectangles_aux (W : Paths K L) (H : K → U) (r : U → ℕ) (d : K → J)
    (hh : ∀ i, IsStationary {x | x ∈ Points L K ∧ H x = i})
    (hr : ∀ j, IsStationary {i | r i = j})
    (hd : ∀ j, IsStationary {z | z ∈ Points L K ∧ d z = j})
    (hu : #U < #L) (hl : #L < #K) :
    Rectangles (fun x y => d (decode H r (W.walk y x))) := by
  intro F hF j
  obtain ⟨w,hw⟩ := lower_end W H F hF hu hl
  obtain ⟨P,hP⟩ := lower W H hh hu hl (station_cof hw) (stationary_points L hl) Subset.rfl
  obtain ⟨Q,hQ⟩ := lower W H hh hu hl (station_cof hP) (hd j) (fun _ hz => hz.1)
  obtain ⟨v,e₁,hv⟩ := upper_end W H F hF hu hl
  obtain ⟨R,e₂,hR⟩ := upper W H r hh hr hu hl (station_cof hv) (Q.2.1 + P.2.2)
  let e := max e₁ e₂
  let N := v.2 + R.2.1 + Q.2.1 + P.2.1 + w.2 + 2
  obtain ⟨z,⟨⟨⟨hz,hcolor⟩,hdown⟩,hez⟩,σ,⟨hσ,hup⟩,hzσ,hm⟩ :=
    W.long hl (station_cof (station_inter hQ (club_tail e))) (station_cof hR) N

  -- Fix the low heights, then choose the three successively higher groups.
  obtain ⟨m,hm'⟩ := list_bound H (W.walk σ z)
  obtain ⟨a,ha⟩ := finite_above ({m,w.1,v.1,P.1,R.1} : Finset U)
  have hlo : m ≤ a := (ha m (by simp)).le
  have hw' : w.1 ≤ a := (ha w.1 (by simp)).le
  have hv' : v.1 ≤ a := (ha v.1 (by simp)).le
  have hp' : P.1 ≤ a := (ha P.1 (by simp)).le
  have hr' : R.1 ≤ a := (ha R.1 (by simp)).le
  let t₃ := max e (W.cut σ z)
  have ht₃ : t₃ < z := max_lt hez (W.small _ _ hzσ hz)
  obtain ⟨z₂,⟨hz₂,hd₂⟩,he₂,h₂z,c,hac,hq⟩ := hdown t₃ ht₃ a
  obtain ⟨b₀,hb₀⟩ := list_bound H (W.walk z z₂)
  obtain ⟨β,⟨hβ,hvβ⟩,hσβ,hcutβ,b,hb,hcode,hbmark⟩ := hup b₀
  obtain ⟨d₀,hd₀⟩ := list_bound H (W.walk β σ)
  let t₂ := max t₃ (W.cut z z₂)
  have ht₂ : t₂ < z₂ := max_lt he₂ (W.small _ _ h₂z hz₂)
  obtain ⟨z₁,⟨hz₁,hw₁⟩,he₁,h₁₂,d',hd',hp⟩ := hd₂ t₂ ht₂ d₀
  let t₁ := max t₂ (W.cut z₂ z₁)
  have ht₁ : t₁ < z₁ := max_lt he₁ (W.small _ _ h₁₂ hz₁)
  obtain ⟨α,hα⟩ := hw₁ t₁ ht₁
  refine ⟨α,β,?_⟩
  intro x hx y hy
  obtain ⟨htx,hx₁,hshort₁⟩ := hα x hx
  obtain ⟨hcuty,hshort₂⟩ := hvβ y hy
  have hβy := hF β y hy
  have hx₂ := hx₁.trans h₁₂
  have hxz := hx₂.trans h₂z
  have hxσ := hxz.trans hzσ
  have hxβ := hxσ.trans hσβ
  have ht₂x : t₂ < x := (max_lt_iff.mp htx).1
  have ht₃x : t₃ < x := (max_lt_iff.mp ht₂x).1
  have hex : e < x := (max_lt_iff.mp ht₃x).1
  have hcuts := max_lt_iff.mp hex
  refine ⟨hxβ.trans hβy, ?_⟩
  have heq : W.walk y x = W.walk y β ++ W.walk β σ ++ W.walk σ z ++
      W.walk z z₂ ++ W.walk z₂ z₁ ++ W.walk z₁ x := by
    rw [W.cat y β x hβy hβ (hcuty.trans_lt hcuts.1) hxβ,
      W.cat β σ x hσβ hσ (hcutβ.trans_lt hcuts.2) hxσ,
      W.cat σ z x hzσ hz (max_lt_iff.mp ht₃x).2 hxz,
      W.cat z z₂ x h₂z hz₂ (max_lt_iff.mp ht₂x).2 hx₂,
      W.cat z₂ z₁ x h₁₂ hz₁ (max_lt_iff.mp htx).2 hx₁]
    simp only [List.append_assoc]
  change d (decode H r (W.walk y x)) = j
  rw [heq, ← hcolor]
  apply congrArg d
  refine decoded H r _ _ _ _ _ _ a b c d' P ?_ hbmark.2.1
    (fun u hu' h => (hbmark.2.2.1 u hu' h).trans hr') hp hp' hq.2.1
    (fun u hu' => (hshort₂.1 u hu').trans hv')
    (fun u hu' => (hm' u hu').trans hlo)
    (fun u hu' => (hshort₁.1 u hu').trans hw') hac
    (fun u hu' => (hb₀ u hu').trans_lt hb)
    (fun u hu' => (hd₀ u hu').trans_lt hd') ?_ _ (W.head z z₂ h₂z)
  · rw [hbmark.1,hq.1,hp.1]
    unfold N at hm
    have := hshort₂.2
    have := hshort₁.2
    omega
  · rw [hq.1,hcode]

/-- A constant-rectangle coloring at the successor of a regular cardinal
strictly above the first uncountable cardinal. -/
theorem rectangles [Nonempty J] (hK : #K = succ #L) (hL : ℵ₁ < #L) (hj : #J ≤ #K) :
    ∃ f : K → K → J, Rectangles f := by
  let M := (ℵ₁ : Cardinal.{0}).ord.ToType
  let _ : Tall M := tall_ord isRegular_aleph_one aleph0_lt_aleph_one
  have hm : #M = ℵ₁ := mk_ord_toType _
  have hu := hm.trans_lt hL
  have hl : #L < #K := (lt_succ _).trans_eq hK.symm
  have hs := stationary_points L hl
  obtain ⟨H,hh⟩ := fibers hK (hu.trans hl).le hs
  obtain ⟨d,hd⟩ := fibers hK hj hs
  have hm' : #M = succ #ℕ := by rw [hm, mk_nat, succ_aleph0]
  obtain ⟨r,hr⟩ := fibers hm' (show #ℕ ≤ #M by rw [hm,mk_nat]; exact aleph0_lt_aleph_one.le) (IsStationary.univ (α := M))
  obtain ⟨W⟩ := paths hK
  exact ⟨_,rectangles_aux W H r d hh (by simpa using hr) hd hu hl⟩

end BL.A3.Walks
