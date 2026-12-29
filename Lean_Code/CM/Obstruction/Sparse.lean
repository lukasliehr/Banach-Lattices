import Lean_Code.CM.Model.Row
import Lean_Code.AM.Selection.Tree

/-! A common almost-disjoint selection for rows of a matrix and for
the quantitative Phillips estimate. Finite truncations suffice. -/

open Filter Topology Set Classical

noncomputable section
namespace BL.CM
namespace Sparse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem signed_sum {I : Type} (φ : E →L[ℝ] ℝ) (s : Finset I) (x : I → E)
    {C : ℝ} (h : ∀ c : I → ℝ, (∀ i, |c i| ≤ 1) → ‖∑ i ∈ s, c i • x i‖ ≤ C) :
    ∑ i ∈ s, |φ (x i)| ≤ ‖φ‖ * C := by
  let c (i : I) := if 0 ≤ φ (x i) then (1:ℝ) else -1
  have he (i : I) : c i * φ (x i) = |φ (x i)| := by
    unfold c
    split
    next ht => rw [abs_of_nonneg ht,one_mul]
    next ht => rw [abs_of_neg (not_le.mp ht),neg_one_mul]
  have hb (i : I) : |c i| ≤ 1 := by unfold c; split <;> simp
  have hh := (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h c hb) (norm_nonneg _))
  rw [Real.norm_eq_abs,map_sum] at hh
  simp only [map_smul, smul_eq_mul,he] at hh
  exact (le_abs_self _).trans hh

def UnitSums (e : ℕ → E) : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i, |c i| ≤ 1) → ‖∑ i ∈ s, c i • e i‖ ≤ 1

variable {e : ℕ → E}

theorem tail (he : UnitSums e) (φ : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) → |φ (∑ i ∈ s, e i)| ≤ δ := by
  have hm := summable_of_sum_le (f := fun i => |φ (e i)|)
    (fun _ => abs_nonneg _) (fun s => signed_sum φ s e (he s))
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hm δ hδ
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range s
  refine ⟨N,fun t ht => ?_⟩
  have hh := hs t (Finset.disjoint_left.mpr
    fun i hi hi' => (Finset.mem_range.mp (hN hi')).not_ge (ht i hi))
  rw [Real.norm_eq_abs] at hh
  rw [map_sum]
  exact ((Finset.abs_sum_le_sum_abs _ t).trans (le_abs_self _)).trans hh.le

theorem thin (he : UnitSums e) (φ : ℕ → E →L[ℝ] ℝ)
    {D : Set ℕ} (hD : D.Infinite) {d δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᶠ i in atTop, d ≤ |φ i (e i)|)
    (hsmall : ∀ F : Finset ℕ, ∀ᶠ i in atTop, |φ i (∑ j ∈ F, e j)| ≤ δ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ range r ⊆ D ∧
      ∀ i ∈ range r, ∀ F : Finset ℕ, i ∈ F → (↑F : Set ℕ) ⊆ range r →
        d - 2*δ ≤ |φ i (∑ j ∈ F, e j)| := by
  have pick (k : ℕ) : ∃ i ∈ D, k ≤ i ∧ d ≤ |φ i (e i)| ∧
      ∀ F : Finset ℕ, F ⊆ Finset.range k → |φ i (∑ j ∈ F, e j)| ≤ δ := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      ((hd.and (eventually_ge_atTop k)).and
        ((eventually_all_finset (Finset.range k).powerset).mpr
          (fun F _ => hsmall F)))
    obtain ⟨i,hi,hi'⟩ := hD.exists_gt M
    obtain ⟨⟨h1,h2⟩,h3⟩ := hM i hi'.le
    exact ⟨i,hi,h2,h1,fun F hF => h3 F (Finset.mem_powerset.mpr hF)⟩
  choose p hp hle hdiag hpast using pick
  have stop (k : ℕ) : ∃ N, p k < N ∧
      ∀ t : Finset ℕ, (∀ i ∈ t, N ≤ i) → |φ (p k) (∑ j ∈ t, e j)| ≤ δ := by
    obtain ⟨N,hN⟩ := tail he (φ (p k)) hδ
    exact ⟨max N (p k+1), by omega,fun t ht => hN t fun i hi => (le_max_left ..).trans (ht i hi)⟩
  choose q hq hfuture using stop
  let L : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 fun _ l => q l
  let r (n : ℕ) := p (L n)
  have hlo (n : ℕ) : L n ≤ r n := hle _
  have hhi (n : ℕ) : r n < L (n+1) := hq _
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun n => (hhi n).trans_le (hlo (n+1))
  have hL : StrictMono L := strictMono_nat_of_lt_succ fun n => (hlo n).trans_lt (hhi _)
  refine ⟨r,hr,by rintro _ ⟨n,rfl⟩; exact hp _,?_⟩
  rintro _ ⟨n,rfl⟩ F hi hF
  let G : Finset ℕ := F.erase (r n)
  let A := G ∩ Finset.range (L n)
  have hAG : A ⊆ G := Finset.inter_subset_left
  have hp' : |φ (r n) (∑ j ∈ A, e j)| ≤ δ :=
    hpast (L n) A Finset.inter_subset_right
  have hf' : |φ (r n) (∑ j ∈ G \ A, e j)| ≤ δ := by
    refine hfuture (L n) _ ?_
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    have hlate : ¬ j < L n := fun ht => hj' (Finset.mem_inter.mpr ⟨hj,Finset.mem_range.mpr ht⟩)
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨k,rfl⟩ := hF hj
    rcases lt_trichotomy k n with hk|hk|hk
    · exact (hlate ((hhi k).trans_le (hL.monotone hk))).elim
    · exact (hne (congrArg r hk)).elim
    · exact (hL.monotone hk).trans (hlo k)
  have hg : |φ (r n) (∑ j ∈ G, e j)| ≤ δ+δ := by
    rw [← Finset.sum_sdiff hAG,map_add]
    exact (abs_add_le ..).trans (add_le_add hf' hp')
  rw [← Finset.add_sum_erase _ _ hi,map_add]
  have ht := abs_sub_le (φ (r n) (e (r n))) (φ (r n) (e (r n)) + φ (r n) (∑ j ∈ G, e j)) 0
  rw [sub_zero, sub_zero,sub_add_cancel_left,abs_neg] at ht
  change _ ≤ |φ (r n) (e (r n)) + φ (r n) (∑ j ∈ G, e j)|
  have hn : d ≤ |φ (r n) (e (r n))| := hdiag _
  linarith

abbrev Branch := BL.Q5.Branch

def initial (A : Set ℕ) (N : ℕ) := (Finset.range N).filter (· ∈ A)
def Trim (x : Set ℕ → E) (e : ℕ → E) (A : Set ℕ) (N : ℕ) :=
  x A - ∑ j ∈ initial A N, e j

/-- Uniform signed bound after erasing all scalar overlaps. -/
def Tests (x : Set ℕ → E) (e : ℕ → E) :=
  ∀ (A : Branch → Set ℕ), Pairwise (fun i j => (A i ∩ A j).Finite) →
    ∀ (s : Finset Branch) (N : ℕ),
      (∀ n ≥ N, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n ∈ A i → n ∉ A j) →
      ∀ c : Branch → ℝ, (∀ i, |c i| ≤ 1) → ‖∑ i ∈ s, c i • Trim x e (A i) N‖ ≤ 2

theorem uncount (s : Set Branch) (h : s.Countable) : ∃ ξ, ξ ∉ s := by
  refine (ne_univ_iff_exists_notMem _).mp fun he => ?_
  rw [he,countable_univ_iff] at h
  let _ : Countable Branch := h
  obtain ⟨u,hu⟩ := exists_surjective_nat Branch
  obtain ⟨i,hi⟩ := hu (fun n => !(u n n))
  have hh := congrFun hi i
  exact (Bool.not_eq_self _).mp hh.symm

theorem exceptions {x : Set ℕ → E} (hx : Tests x e) (A : Branch → Set ℕ)
    (hA : Pairwise (fun i j => (A i ∩ A j).Finite))
    (φ : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    {i | ∀ N > k, δ < |φ (Trim x e (A i) N)|}.Finite := by
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (‖φ‖ * 2 / δ)
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have hov : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n ∈ A i → n ∉ A j := by
    refine (eventually_all_finset s).mpr (fun i _ =>
      (eventually_all_finset s).mpr (fun j _ => ?_))
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    have hg := (hA h).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hg
    exact hg.mono fun _ he _ hi hj => he ⟨hi,hj⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hov
  let M := max N (k+1)
  have he : ∑ i ∈ s, δ ≤ ‖φ‖ * 2 :=
    (Finset.sum_le_sum (s := s) (g := fun i => |φ (Trim x e (A i) M)|)
      fun i hi => (hs hi M (Nat.lt_of_succ_le (le_max_right ..))).le).trans
      (signed_sum φ s _ (hx A hA s M (fun n hn => hN n ((le_max_left ..).trans hn))))
  rw [Finset.sum_const,hcard,nsmul_eq_mul] at he
  exact (div_lt_iff₀ hδ).mp hn |>.not_ge he

theorem select (he : UnitSums e) {x : Set ℕ → E} (hx : Tests x e)
    (φ : ℕ → E →L[ℝ] ℝ) {D : Set ℕ} (hD : D.Infinite) {d δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᶠ i in atTop, d ≤ |φ i (e i)|)
    (hsmall : ∀ F : Finset ℕ, ∀ᶠ i in atTop, |φ i (∑ j ∈ F, e j)| ≤ δ) :
    ∃ A ⊆ D, A.Infinite ∧ ∀ i ∈ A, d - 3*δ ≤ |φ i (x A)| := by
  obtain ⟨r,hr,hsub,hthin⟩ := thin he φ hD hδ hd hsmall
  let A (ξ : Branch) := r '' Q5.Select.path ξ
  have hi (ξ : Branch) : (A ξ).Infinite :=
    (Q5.Select.path_infinite ξ).image hr.injective.injOn
  have ha : Pairwise (fun i j => (A i ∩ A j).Finite) := by
    intro i j hij
    unfold A
    rw [← Set.image_inter hr.injective]
    exact (Q5.Select.path_inter hij).image _
  let bad (n : ℕ) := {i | ∀ N > n, δ < |φ n (Trim x e (A i) N)|}
  obtain ⟨ξ,hξ⟩ := uncount (⋃ n, bad n)
    (countable_iUnion fun n => (exceptions hx A ha (φ n) hδ n).countable)
  have hsub' : A ξ ⊆ range r := image_subset_range _ _
  refine ⟨A ξ,hsub'.trans hsub,hi ξ,fun n hn => ?_⟩
  have hnot : ¬ ∀ N > n, δ < |φ n (Trim x e (A ξ) N)| :=
    fun h => hξ (mem_iUnion.mpr ⟨n,h⟩)
  push Not at hnot
  obtain ⟨N,hN,he⟩ := hnot
  have hv := hthin n (hsub' hn) (initial (A ξ) N)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN,hn⟩)
    (fun _ hm => hsub' (Finset.mem_filter.mp hm).2)
  rw [Trim,map_sub] at he
  have h := abs_sub_le (φ n (∑ j ∈ initial (A ξ) N, e j)) (φ n (x (A ξ))) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h
  linarith

end Sparse
end BL.CM
