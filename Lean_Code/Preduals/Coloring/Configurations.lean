import Lean_Code.Preduals.Coloring.Rectangle

/-!
# From constant rectangles to finite configurations

To select two different colors on a matching it suffices to find one
bit on which each source differs from its target. On a cofinal family
of pairs this bit and its orientation can be held fixed.
-/

open Cardinal Order Set
noncomputable section
namespace BL.A3

/-- The two consequences of the coloring used in the array norm.
Pairs may be given by any two injective enumerations, even if a source
from one pair also occurs as the target of another pair. -/
structure StrongColoring {K C : Type} (c : K → K → C) : Prop where
  symm : ∀ i j, c i j = c j i
  clique : ∀ T : Set K, #K ≤ #T → ∀ h : C, ∀ n : ℕ,
    ∃ s : Finset K, (s : Set K) ⊆ T ∧ s.card = n ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i j = h
  pairs : ∀ {I : Type} (src dst : I → K), #K ≤ #I →
    Function.Injective src → Function.Injective dst → (∀ i, src i ≠ dst i) →
    ∀ h g : C, ∀ n : ℕ, ∃ s : Finset I, s.card = n ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c (src i) (src j) = h) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c (dst i) (dst j) = g)

/-- Regard a symmetric coloring as a function on unordered pairs. -/
def StrongColoring.unordered {K C : Type} {c : K → K → C}
    (h : StrongColoring c) : Sym2 K → C := Sym2.lift ⟨c,h.symm⟩

namespace Walks

variable {K I J C L : Type} [LinearOrder K]

/-- At each step join two finite groups, keeping the resulting group
above any prescribed bound. -/
private theorem grow {f : K → K → J} (hf : Rectangles f) (j : J)
    (x y : I → K) (P : I → Prop) (R : I → I → Prop)
    (hs : ∀ i k, R i k → R k i)
    (hcross : ∀ i k, P i → P k → x i < x k → y i < y k →
      f (x i) (x k) = j → f (y i) (y k) = j → R i k)
    (hp : ∀ a : K, ∃ i, P i ∧ a < x i ∧ a < y i) (n : ℕ) (a : K) :
    ∃ s : Finset I, n < s.card ∧ (∀ i ∈ s, P i ∧ a < x i ∧ a < y i) ∧
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → R i k := by
  classical
  induction n generalizing a with
  | zero =>
    obtain ⟨i,hi⟩ := hp a
    exact ⟨{i},by simp,by simpa using hi,by simp⟩
  | succ n ih =>
    choose B hcard hmem hr using fun b => ih (max a b)
    let F (b : K) := (B b).image x ∪ (B b).image y
    have hF (b z : K) (hz : z ∈ F b) : b < z := by
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact (max_lt_iff.mp (hmem b i hi).2.1).2
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact (max_lt_iff.mp (hmem b i hi).2.2).2
    have hx (b : K) (i : I) (hi : i ∈ B b) : x i ∈ F b :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem x hi))
    have hy (b : K) (i : I) (hi : i ∈ B b) : y i ∈ F b :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem y hi))
    obtain ⟨l,r,h⟩ := hf F hF j
    have hd : Disjoint (B l) (B r) :=
      Finset.disjoint_left.mpr fun i hi hi' => (h _ (hx _ _ hi) _ (hx _ _ hi')).1.ne rfl
    have hc (i k) (hi : i ∈ B l) (hk : k ∈ B r) : R i k := by
      obtain ⟨h₁,h₂⟩ := h _ (hx _ _ hi) _ (hx _ _ hk)
      obtain ⟨h₃,h₄⟩ := h _ (hy _ _ hi) _ (hy _ _ hk)
      exact hcross i k (hmem _ _ hi).1 (hmem _ _ hk).1 h₁ h₃ h₂ h₄
    have ha (b) (i) (hi : i ∈ B b) : P i ∧ a < x i ∧ a < y i :=
      ⟨(hmem b i hi).1, (max_lt_iff.mp (hmem b i hi).2.1).1,
        (max_lt_iff.mp (hmem b i hi).2.2).1⟩
    refine ⟨B l ∪ B r, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd]
      have := hcard l
      have := hcard r
      omega
    · exact fun i hi => (Finset.mem_union.mp hi).elim (ha l i) (ha r i)
    · intro i hi k hk hik
      rcases Finset.mem_union.mp hi with hi | hi <;>
        rcases Finset.mem_union.mp hk with hk | hk
      · exact hr _ _ hi _ hk hik
      · exact hc _ _ hi hk
      · exact hs _ _ (hc _ _ hk hi)
      · exact hr _ _ hi _ hk hik

variable [WellFoundedLT K] [Tall K]

private theorem many {f : K → K → J} (hf : Rectangles f) (j : J)
    (x y : I → K) (P : I → Prop) (R : I → I → Prop)
    (hs : ∀ i k, R i k → R k i)
    (hcross : ∀ i k, P i → P k → x i < x k → y i < y k →
      f (x i) (x k) = j → f (y i) (y k) = j → R i k)
    (hp : ∀ a : K, ∃ i, P i ∧ a < x i ∧ a < y i) (n : ℕ) :
    ∃ s : Finset I, s.card = n ∧ (∀ i ∈ s, P i) ∧
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → R i k := by
  obtain ⟨s,hc,hm,hr⟩ := grow hf j x y P R hs hcross hp n (Classical.arbitrary K)
  obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq hc.le
  exact ⟨t,he,fun i hi => (hm _ (ht hi)).1,fun i hi k hk => hr i (ht hi) k (ht hk)⟩

private theorem prefix_small (a : K) : #(Iic a) < #K :=
  mk_Iic_lt a ord_cardinalMk Tall.unc.le

private theorem many_pairs (x y : I → K) (hi : #K ≤ #I)
    (hx : Function.Injective x) (hy : Function.Injective y) (a : K) :
    ∃ i, a < x i ∧ a < y i := by
  have hs : #(x ⁻¹' Iic a ∪ y ⁻¹' Iic a : Set I) < #I := by
    refine ((mk_union_le _ _).trans_lt (add_lt_of_lt Tall.unc.le ?_ ?_)).trans_le hi
    · exact (mk_preimage_of_injective _ _ hx).trans_lt (prefix_small a)
    · exact (mk_preimage_of_injective _ _ hy).trans_lt (prefix_small a)
  obtain ⟨i,h⟩ := compl_nonempty_of_mk_lt_mk hs
  exact ⟨i,lt_of_not_ge (fun h' => h (Or.inl h')),lt_of_not_ge (fun h' => h (Or.inr h'))⟩

/-- A fixed bit that separates the two coordinates on a cofinal collection
of ordered pairs. -/
private theorem separating_bit (d : K ↪ Set L) (hl : #L < #K)
    (x y : I → K) (hi : #K ≤ #I)
    (hx : Function.Injective x) (hy : Function.Injective y) (hne : ∀ i, x i ≠ y i) :
    ∃ b : L × Bool, ∀ a : K, ∃ i,
      ((b.1 ∈ d (x i) ↔ b.2 = true) ∧ (b.1 ∈ d (y i) ↔ b.2 = false)) ∧
      a < x i ∧ a < y i := by
  classical
  let P (i : I) (b : L × Bool) :=
    (b.1 ∈ d (x i) ↔ b.2 = true) ∧ (b.1 ∈ d (y i) ↔ b.2 = false)
  have pick (i : I) : ∃ b, P i b := by
    have h : ¬∀ z, z ∈ d (x i) ↔ z ∈ d (y i) := fun h =>
      hne i (d.injective (Set.ext h))
    obtain ⟨z,hz⟩ := not_forall.mp h
    by_cases hzx : z ∈ d (x i)
    · have hzy : z ∉ d (y i) := fun h => hz (iff_of_true hzx h)
      exact ⟨(z,true), by simp [P,hzx,hzy]⟩
    · have hzy : z ∈ d (y i) := by
        by_contra h
        exact hz (iff_of_false hzx h)
      exact ⟨(z,false), by simp [P,hzx,hzy]⟩
  have hb : #(L × Bool) < cof K := by
    rw [mk_prod,lift_id,lift_id,mk_bool,cof_eq_cardinalMk, mul_two]
    exact add_lt_of_lt Tall.unc.le hl hl
  obtain ⟨b,hb'⟩ := cofinal_choice hb
    (fun a b => ∃ i, P i b ∧ a < x i ∧ a < y i) (by
      intro a
      obtain ⟨i,h₁,h₂⟩ := many_pairs x y hi hx hy a
      obtain ⟨b,hm⟩ := pick i
      exact ⟨b,i,hm,h₁,h₂⟩)
  refine ⟨b, fun a => ?_⟩
  obtain ⟨w,⟨i,hp,hx',hy'⟩,haw⟩ := hb' a
  exact ⟨i,hp,haw.trans_lt hx',haw.trans_lt hy'⟩

/-- Use the bit of the smaller vertex to decide between the two available
colors. Repeated colors on a rectangle give the ordinary clique case. -/
theorem amplify [Nonempty L] (d : K ↪ Set L) (hl : #L < #K)
    (f : K → K → L × C × C) (hf : Rectangles f) :
    ∃ c : K → K → C, StrongColoring c := by
  classical
  let read (x : K) (j : L × C × C) := if j.1 ∈ d x then j.2.1 else j.2.2
  let c (x y : K) := read (min x y) (f (min x y) (max x y))
  have sym (x y) : c x y = c y x := by unfold c; rw [min_comm, max_comm]
  have at_lt (x y) (h : x < y) : c x y = read x (f x y) := by
    unfold c
    rw [min_eq_left h.le,max_eq_right h.le]
  refine ⟨c,sym,?_,?_⟩
  · intro T ht h n
    have hp (a : K) : ∃ i, i ∈ T ∧ a < i ∧ a < i := by
      have hn : ¬T ⊆ Iic a := fun h => (prefix_small a).not_ge (ht.trans (mk_le_mk_of_subset h))
      obtain ⟨i,hi,h'⟩ := Set.not_subset.mp hn
      exact ⟨i,hi,lt_of_not_ge h',lt_of_not_ge h'⟩
    obtain ⟨s,hs,hsub,hcol⟩ := many hf (Classical.arbitrary L,h,h) id id (· ∈ T)
      (fun i k => c i k = h) (fun i k he => (sym k i).trans he) (by
        intro i k _ _ hik _ he _
        change f i k = _ at he
        rw [at_lt i k hik,he]
        simp [read]) hp n
    exact ⟨s,fun _ hi => hsub _ hi,hs,hcol⟩
  · intro I x y hi hx hy hne h g n
    obtain ⟨b,hb⟩ := separating_bit d hl x y hi hx hy hne
    let j : L × C × C := if b.2 then (b.1,h,g) else (b.1,g,h)
    let P (i : I) := (b.1 ∈ d (x i) ↔ b.2 = true) ∧ (b.1 ∈ d (y i) ↔ b.2 = false)
    let R (i k : I) := c (x i) (x k) = h ∧ c (y i) (y k) = g
    have hr (i k) (he : R i k) : R k i :=
      ⟨(sym _ _).trans he.1,(sym _ _).trans he.2⟩
    have hc (i k) (pi : P i) (_ : P k) (h₁ : x i < x k) (h₂ : y i < y k)
        (hx' : f (x i) (x k) = j) (hy' : f (y i) (y k) = j) : R i k := by
      unfold R
      rw [at_lt _ _ h₁,at_lt _ _ h₂,hx',hy']
      cases hb' : b.2 <;> simp [j,hb',read,pi.1,pi.2]
    obtain ⟨s,hs,_,hcol⟩ := many hf j x y P R hr hc hb n
    exact ⟨s,hs,fun i hi k hk h => (hcol i hi k hk h).1,
      fun i hi k hk h => (hcol i hi k hk h).2⟩

end Walks
end BL.A3
