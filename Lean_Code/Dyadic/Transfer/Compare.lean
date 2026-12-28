import Lean_Code.Dyadic.Transfer.Select

/-! # Simultaneous transfer and comparison of the retained blocks -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
open BL.Q8.Transfer

/-- Both sequences use one subsequence and disjoint level ranges across
successive indices. Each one may discard any asymptotically negligible
set of coordinates. -/
theorem transfer_pair (P : Profile X) (x y : ℕ → X) (A B : ℕ → Set Cell)
    (hx : Semi x) (hy : Semi y) (hnx : CoordNull P x) (hny : CoordNull P y)
    (hA : SmallOutside P x A) (hB : SmallOutside P y B) :
    ∃ (g : ℕ → ℕ) (F G : ℕ → Finset Cell), StrictMono g ∧ Ordered (fun i => F i ∪ G i) ∧
      (∀ i, ∀ c ∈ F i, c ∈ A (g i)) ∧ (∀ i, ∀ c ∈ G i, c ∈ B (g i)) ∧
      Tracks (x ∘ g) (retained P (x ∘ g) F) ∧ Tracks (y ∘ g) (retained P (y ∘ g) G) := by
  obtain ⟨a,M,ha,hx⟩ := hx
  obtain ⟨b,N,hb,hy⟩ := hy
  obtain ⟨g,F,G,hg,ho,hF,hG⟩ := select_pair P x y A B hnx hny hA hB ha hb
  have hoF : Ordered F := fun i j h c hc d hd =>
    ho i j h c (mem_union_left _ hc) d (mem_union_left _ hd)
  have hoG : Ordered G := fun i j h c hc d hd =>
    ho i j h c (mem_union_right _ hc) d (mem_union_right _ hd)
  exact ⟨g,F,G,hg,ho,fun i => (hF i).1,fun i => (hG i).1,
    tracks P (x ∘ g) F ha (B := M) (fun i => hx (g i)) hoF (fun i => (hF i).2),
    tracks P (y ∘ g) G hb (B := N) (fun i => hy (g i)) hoG (fun i => (hG i).2)⟩

theorem smallOutside_univ (P : Profile X) (x : ℕ → X) :
    SmallOutside P x (fun _ => Set.univ) := by
  intro ε hε
  refine Eventually.of_forall fun i s hs => ?_
  have he : s = ∅ := eq_empty_of_forall_notMem fun c hc => hs c hc (Set.mem_univ c)
  simp [he,test,W,hε.le]

theorem transfer (P : Profile X) (x : ℕ → X) (hx : Semi x) (hn : CoordNull P x) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ v, Tracks (x ∘ g) v := by
  obtain ⟨g,F,_,hg,_,_,_,ht,_⟩ := transfer_pair P x x _ _ hx hx hn hn
    (smallOutside_univ P x) (smallOutside_univ P x)
  exact ⟨g,hg,_,ht⟩

theorem Compare.subseq {x y : ℕ → X} (h : Compare x y) {g : ℕ → ℕ} (hg : Function.Injective g) :
    Compare (x ∘ g) (y ∘ g) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  intro s c
  have he := hh (s.image g) (Function.extend g c (fun _ => 0))
  rw [sum_image hg.injOn, sum_image hg.injOn] at he
  simpa only [hg.extend_apply,Function.comp_apply] using he

theorem Tracks.compare {x y : ℕ → X} {u v : ℕ → Vec}
    (hu : Tracks x u) (hv : Tracks y v) (h : Compare x y) : Dominates u v := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨16*K^2,by positivity,?_⟩
  intro s c hc
  let a (i : ℕ) := Real.sqrt (c i)
  have he (i) : a i ^ 2 = c i := Real.sq_sqrt (hc i)
  have h₁ := hu.ge s a
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hh s a) 2
  have h₃ := hv.le s a
  simp only [he] at h₁ h₃
  rw [mul_pow] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg K)]

/-- Masks at the same index are disjoint by hypothesis. Between indices,
their containing level ranges are disjoint by construction. -/
theorem transfer_disjoint {P : Profile X} {x y : ℕ → X} {g : ℕ → ℕ}
    {A B : ℕ → Set Cell} {F G : ℕ → Finset Cell}
    (ho : Ordered (fun i => F i ∪ G i))
    (hF : ∀ i, ∀ c ∈ F i, c ∈ A (g i)) (hG : ∀ i, ∀ c ∈ G i, c ∈ B (g i))
    (hdis : ∀ i, Disjoint (A i) (B i)) :
    Separated (retained P (x ∘ g) F) (retained P (y ∘ g) G) := by
  intro i j
  apply W_disjoint
  apply disjoint_left.mpr
  intro c hc hd
  rcases lt_trichotomy i j with hij | hij | hij
  · exact lt_irrefl _ (ho i j hij c (mem_union_left _ hc) c (mem_union_right _ hd))
  · subst j
    exact Set.disjoint_left.mp (hdis _) (hF i c hc) (hG i c hd)
  · exact lt_irrefl _ (ho j i hij c (mem_union_right _ hd) c (mem_union_left _ hc))

theorem separated (P : Profile X) (x y : ℕ → X) (A B : ℕ → Set Cell)
    (hx : Semi x) (hy : Semi y) (hnx : CoordNull P x) (hny : CoordNull P y)
    (hA : SmallOutside P x A) (hB : SmallOutside P y B) (hdis : ∀ i, Disjoint (A i) (B i)) :
    ¬ (Compare x y ∧ Compare y x) := by
  obtain ⟨g,F,G,hg,ho,hF,hG,hu,hv⟩ := transfer_pair P x y A B hx hy hnx hny hA hB
  rintro ⟨h,h'⟩
  exact tight hu.blocks hv.blocks hu.positive hv.positive hu.lower hv.lower
    (transfer_disjoint ho hF hG hdis)
    ⟨hu.compare hv (h.subseq hg.injective),hv.compare hu (h'.subseq hg.injective)⟩

end BL.Q8
end
