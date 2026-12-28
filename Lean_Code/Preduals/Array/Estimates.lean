import Lean_Code.Preduals.Array.Space

/-! # Bounds for finite sets of coordinates in the colored array -/

open Finset
open scoped Classical
noncomputable section
namespace BL.A3
variable {D : Coordinate} {K : Type} {c : Coloring D K}

namespace Test
variable (q : Test c)

def support : Finset K := univ.biUnion q.group

theorem mem_support {i : K} (j : q.J) (hi : i ∈ q.group j) : i ∈ q.support :=
  mem_biUnion.mpr ⟨j,mem_univ _,hi⟩

theorem sum_mass_le (x : K → D.E) (s : Finset K) (h : ∀ i ∉ s, x i = 0) :
    ∑ j : q.J, q.mass x j ≤ ∑ i ∈ s, ‖x i‖ ^ 4 := by
  calc
    _ ≤ ∑ j : q.J, ∑ i ∈ q.group j, ‖x i‖ ^ 4 :=
      sum_le_sum fun j _ => sum_le_sum fun i _ =>
        pow_le_pow_left₀ (D.p_nonneg _ _) (D.p_le _ _) 4
    _ = ∑ i ∈ q.support, ‖x i‖ ^ 4 := by
      exact (sum_biUnion (s := univ) (t := q.group) (q.disj.set_pairwise _)).symm
    _ = ∑ i ∈ q.support ∩ s, ‖x i‖ ^ 4 := by
      refine (sum_subset inter_subset_left ?_).symm
      intro i hi hn
      have hh : i ∉ s := fun hs => hn (mem_inter.mpr ⟨hi,hs⟩)
      simp [h i hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity

theorem upper (x : K → D.E) (s : Finset K) (h : ∀ i ∉ s, x i = 0) :
    q.energy x ≤ (∑ i ∈ s, ‖x i‖ ^ 4) ^ 2 := by
  refine (sum_sq_le_sq_sum_of_nonneg fun j _ => q.mass_nn x j).trans ?_
  exact pow_le_pow_left₀ (sum_nonneg (fun j _ => q.mass_nn x j)) (q.sum_mass_le x s h) _

/-- Only indices in s matter when x vanishes off s. -/
theorem mass_restrict (x : K → D.E) (s : Finset K) (h : ∀ i ∉ s, x i = 0) (j : q.J) :
    q.mass x j = ∑ i ∈ q.group j ∩ s, D.p (q.label j) (x i)^4 := by
  refine (sum_subset inter_subset_left ?_).symm
  intro i hi hn
  have he : i ∉ s := fun hs => hn (mem_inter.mpr ⟨hi,hs⟩)
  simp [h i he, Coordinate.p]

theorem total_card (s : Finset K) :
    ∑ j : q.J, ((q.group j ∩ s).card : ℝ) ≤ s.card := by
  have hd : (↑(univ : Finset q.J) : Set q.J).PairwiseDisjoint (fun j => q.group j ∩ s) := by
    intro i _ j _ hij
    exact (q.disj hij).mono inter_subset_left inter_subset_left
  have h : (univ.biUnion (fun j => q.group j ∩ s)) ⊆ s := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hi).2
  have hh := card_le_card h
  rw [card_biUnion hd] at hh
  exact_mod_cast hh



theorem clique_bound (x : K → D.E) (s : Finset K)
    (hx : ∀ i ∉ s, x i = 0) {M a : ℝ} (hM : ∀ i ∈ s, ‖x i‖ ≤ M)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ h, c i j = some h → ∀ l ∈ s, D.p h (x l) ≤ a) :
    q.energy x ≤ (s.card : ℝ)^2 * a^8 + s.card * M^8 := by
  let k (j : q.J) : ℝ := (q.group j ∩ s).card
  have hn (j) : 0 ≤ k j := Nat.cast_nonneg _
  have hrow (j : q.J) :
      q.mass x j ^ 2 ≤ k j ^ 2 * a^8 + k j * M^8 := by
    rw [mass_restrict _ x s hx]
    have hbound {b : ℝ} (hb : ∀ i ∈ q.group j ∩ s, D.p (q.label j) (x i) ≤ b) :
        (∑ i ∈ q.group j ∩ s, D.p (q.label j) (x i)^4) ^ 2 ≤ k j ^ 2 * b^8 := by
      have hh := sum_le_sum (s := q.group j ∩ s)
        (fun i hi => pow_le_pow_left₀ (D.p_nonneg _ _) (hb i hi) 4)
      rw [sum_const, nsmul_eq_mul] at hh
      refine (pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) hh 2).trans_eq ?_
      rw [mul_pow, ← pow_mul]
    by_cases h : (q.group j ∩ s).card ≤ 1
    · have h' : k j ≤ 1 := by unfold k; exact_mod_cast h
      refine le_trans (hbound (b := M) fun i hi => (D.p_le _ _).trans
        (hM _ (mem_inter.mp hi).2)) ?_
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith [hn j]) (by positivity))
    · obtain ⟨i,hi,l,hl,hil⟩ := Finset.one_lt_card.mp (lt_of_not_ge h)
      have hh := ha i (mem_inter.mp hi).2 l (mem_inter.mp hl).2 hil (q.label j)
        (q.clique j i (mem_inter.mp hi).1 l (mem_inter.mp hl).1 hil)
      exact (hbound (fun t ht => hh t (mem_inter.mp ht).2)).trans
        (le_add_of_nonneg_right (mul_nonneg (hn _) (by positivity)))
  have ht : ∑ j, k j ≤ s.card := q.total_card s
  refine le_trans (sum_le_sum (fun j _ => hrow j)) ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  have hs : ∑ j, k j ^ 2 ≤ (s.card : ℝ)^2 :=
    (sum_sq_le_sq_sum_of_nonneg (fun j _ => hn j)).trans
      (pow_le_pow_left₀ (sum_nonneg fun j _ => hn j) ht _)
  exact add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
    (mul_le_mul_of_nonneg_right ht (by positivity))

end Test

namespace Arrays

theorem single_bound (q : Test c) (i : K) (y : D.E) :
    q.size (Pi.single i y) ≤ ‖y‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (norm_nonneg y)
  rw [Test.size_pow]
  simpa only [sum_singleton, Pi.single_eq_same, ← pow_mul] using
    q.upper (Pi.single i y) {i}
      (fun j hj => Pi.single_eq_of_ne (M := fun _ : K => D.E) (show j ≠ i by simpa using hj) y)

def insert (c : Coloring D K) (i : K) : D.E →ₗᵢ[ℝ] Arrays c := by
  let b (y : D.E) : Arrays c := (show ↥(finiteTests c) from
    ⟨Pi.single i y, ‖y‖, fun q => single_bound q i y⟩)
  have he (y) : (b y).val = Pi.single i y := rfl
  refine ⟨{ toFun := b, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    apply ext
    intro j
    by_cases h : j = i <;> simp [he, h]
  · intro a x
    apply ext
    intro j
    by_cases h : j = i <;> simp [he, h]
  · intro x
    change ‖b x‖ = ‖x‖
    refine le_antisymm (norm_le (fun q => single_bound q i x)) ?_
    simpa only [he, Pi.single_eq_same] using coord_le (b x) i

@[simp] theorem insert_val (i : K) (x : D.E) : (insert c i x).val = Pi.single i x := rfl

theorem clique_le (x : Arrays c) {s : Finset K} {h : D.H} (hs : Clique c (some h) s) :
    (∑ i ∈ s, D.p h (x.val i)^4)^2 ≤ ‖x‖^8 := by
  let q := Test.one c h s hs
  exact (single_le_sum (f := fun j : q.J => q.mass x.val j ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ (show q.J from ()))).trans (energy_le x q)

end Arrays
end BL.A3

