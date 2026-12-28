import Lean_Code.Approximation.Product.Partition
import Lean_Code.Approximation.Trace.Drop

/-! # Incidence coefficients and the cover of ordered sibling pairs -/

open MeasureTheory
noncomputable section

namespace BL.A1

variable (C : ∀ n, Codes n)

theorem a_nonneg (n : ℕ) (j : Rect n) (p : Prefix (n+1)) : 0 ≤ a C n j p := by
  unfold a
  split <;> norm_num

theorem b_nonneg (n : ℕ) (j : Rect n) (p : Prefix (n+1)) : 0 ≤ b C n j p := by
  unfold b
  split <;> positivity

theorem a_pref (n : ℕ) (j : Rect n) (x : Ω) :
    a C n j (pref (n+1) x) = (A C n j).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ A C n j <;> simp [a, hx]

theorem b_pref (n : ℕ) (j : Rect n) (x : Ω) :
    b C n j (pref (n+1) x) =
      (B C n j).indicator (fun _ => (16 : ℝ) / d (n+1)) x := by
  by_cases hx : x ∈ B C n j <;> simp [b, hx]

theorem cell_subset_A (n : ℕ) (j : Rect n) (p : Prefix (n+1)) :
    cell (n+1) p ⊆ A C n j ↔ leftAt C n j p := by
  obtain ⟨x, rfl⟩ := pref_surjective (n+1) p
  refine ⟨fun h => h rfl, ?_⟩
  intro h y hy
  rw [← leftAt_pref, (mem_cell _ _ _).mp hy]
  exact h

theorem cell_subset_B (n : ℕ) (j : Rect n) (p : Prefix (n+1)) :
    cell (n+1) p ⊆ B C n j ↔ rightAt C n j p := by
  obtain ⟨x, rfl⟩ := pref_surjective (n+1) p
  refine ⟨fun h => h rfl, ?_⟩
  intro h y hy
  rw [← rightAt_pref, (mem_cell _ _ _).mp hy]
  exact h

/-- Orient the sign so the first of the two values is positive. -/
private theorem orient (n : ℕ) (i : Fin (d (n+1))) (x y : G (n+1))
    (h : (C (n+1)).b i ⬝ᵥ x ≠ (C (n+1)).b i ⬝ᵥ y) :
    ∃ s : Bool, σ C n (i,s) x = 1 ∧ σ C n (i,s) y = -1 := by
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  by_cases hx : (C (n+1)).b i ⬝ᵥ x = 0
  · have hy : (C (n+1)).b i ⬝ᵥ y ≠ 0 := by rw [← hx]; exact Ne.symm h
    exact ⟨false, by simp [σ, Walsh.χ, hx, hy]⟩
  · have hy : (C (n+1)).b i ⬝ᵥ y = 0 := by
      rcases two ((C (n+1)).b i ⬝ᵥ y) with hy | hy
      · exact hy
      · exact (h (((two _).resolve_left hx).trans hy.symm)).elim
    exact ⟨true, by simp [σ, Walsh.χ, hx, hy]⟩

open scoped Classical in
/-- Each separating coordinate form gives a distinct rectangle with the
required orientation. -/
theorem cover_card (n : ℕ) (i k : Prefix (n+1)) (hne : i ≠ k) (hp : parent i = parent k) :
    d (n+1) / 16 ≤
      ((Finset.univ.filter fun j => leftAt C n j i) ∩
       (Finset.univ.filter fun j => rightAt C n j k)).card := by
  have hlast : last i ≠ last k := by
    intro he
    apply hne
    calc
      i = append (parent i) (last i) := (append_parent_last i).symm
      _ = append (parent k) (last k) := by rw [hp, he]
      _ = k := append_parent_last k
  let c := C (n+1)
  have pick (l : Fin (d (n+1))) : ∃ s : Bool,
      c.b l ⬝ᵥ last i ≠ c.b l ⬝ᵥ last k →
      σ C n (l,s) (last i) = 1 ∧ σ C n (l,s) (last k) = -1 := by
    by_cases h : c.b l ⬝ᵥ last i ≠ c.b l ⬝ᵥ last k
    · obtain ⟨s, hs⟩ := orient C n l _ _ h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨false, fun h' => (h h').elim⟩
  choose s hs using pick
  let j (l : Fin (d (n+1))) : Rect n := ((l,s l), (C n).π (l,s l) (last (parent i)))
  refine (c.separation _ _ hlast).trans (Finset.card_le_card_of_injOn j ?_ ?_)
  · intro l hl
    have hu := hs l (Finset.mem_filter.mp hl).2
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hu.1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
         change (C n).π (l,s l) (last (parent k)) = _
         rw [← hp], hu.2⟩⟩
  · exact fun _ _ _ _ h => congrArg (fun r : Rect n => r.1.1) h

/-- Coverage after the right sides have been weighted by 16/d. -/
theorem cover (n : ℕ) (i k : Prefix (n+1)) (hne : i ≠ k) (hp : parent i = parent k) :
    1 ≤ ∑ j, a C n j i * b C n j k := by
  classical
  let S := Finset.univ.filter fun j => leftAt C n j i
  let T := Finset.univ.filter fun j => rightAt C n j k
  have hdiv : 16 ∣ d (n+1) := by
    exact pow_dvd_pow 2 (show 4 ≤ 10 + (n+1) by omega)
  have hcard : (d (n+1) : ℝ) / 16 ≤ ((S ∩ T).card : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact_mod_cast (show d (n+1) ≤ (S ∩ T).card * 16 from
      calc
        d (n+1) = d (n+1) / 16 * 16 := (Nat.div_mul_cancel hdiv).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (cover_card C n i k hne hp))
  have hd : 0 < (d (n+1) : ℝ) := by unfold d; positivity
  simpa only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, a, b] using
    weighted_cover_of_card S T (d (n+1)) hd hcard

end BL.A1
