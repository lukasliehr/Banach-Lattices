import Lean_Code.Preduals.Atoms.Symbols

/-!
# Compact atomic obstruction on a selected coordinate

Every compact collection of nonzero atoms misses some integer in each
symbol coordinate. Uncountably many coordinates ensure that one integer
is missed infinitely often. The corresponding tests have values arbitrarily
close to one on the state and vanish on the selected positive part.
-/

open Filter Topology Set
open scoped BL
namespace BL.A3
open Atoms

private theorem repeats (g : Index → ℕ) : ∃ k, {i | g i = k}.Infinite := by
  by_contra hn
  have hc (k : ℕ) : {i | g i = k}.Countable :=
    (Set.not_infinite.mp fun hi => hn ⟨k,hi⟩).countable
  have h : (Set.univ : Set Index).Countable := by
    apply (countable_iUnion hc).mono
    exact fun i _ => mem_iUnion.mpr ⟨g i,rfl⟩
  have hu : (Set.Icc (0 : ℝ) 1).Countable := by
    refine (h.image Subtype.val).mono ?_
    exact fun i hi => ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  exact zero_lt_one.not_ge (Cardinal.Real.Icc_countable_iff.mp hu)

private theorem tests_limit (k : ℕ) :
    Tendsto (fun n : ℕ => 1 - (1 - (1/2 : ℝ)^(k+1)) ^ n) atTop (𝓝 1) := by
  have h₀ : 0 ≤ 1 - (1/2 : ℝ)^(k+1) :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have h₁ : 1 - (1/2 : ℝ)^(k+1) < 1 := sub_lt_self _ (by positivity)
  simpa only [sub_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_sub 1

/-- No coordinate can have all the properties forced by the coloring
under an isomorphism with a lattice dual. -/
theorem impossible (D : Coordinate) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (U : D.E →L[ℝ] StrongDual ℝ Y) (L : ℝ) (h : Selected D U L) : False := by
  obtain ⟨K,hk,hka,hk0,x,hx,hlt⟩ := piece h
  choose g hg using missing h hk hka hk0
  obtain ⟨k,hk⟩ := repeats g
  apply hlt.not_ge
  refine le_of_tendsto' (tests_limit k) fun n => ?_
  obtain ⟨s,hs,hcard⟩ := hk.exists_subset_card_eq n
  have hz : D.eval (D.batch k s) x = 0 := by
    refine vanish_on_hull h hka hk0 hx _ ?_
    intro y hy hat
    apply D.batch_zero y hat k s
    intro i hi
    rw [← (show g i = k from hs hi)]
    exact hg i y hy
  have hb := (le_abs_self _).trans (D.eval_le (D.batch k s) (D.state - x))
  rw [map_sub,hz,sub_zero,D.eval_apply,D.batch_state,hcard] at hb
  exact hb

end BL.A3
