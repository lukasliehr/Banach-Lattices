import Lean_Code.Dyadic.Trees.Pairs

/-! # Finite sums with one exception and successive choices -/

open Finset Classical
noncomputable section
namespace BL.Q8.Tree

/-- A choice can depend on the complete finite past. -/
theorem history {B : Type} [Nonempty B] (R : ℕ → (ℕ → B) → B → Prop)
    (step : ∀ i g, ∃ b, R i g b)
    (congr : ∀ i g h b, (∀ j, j < i → g j = h j) → R i g b → R i h b) :
    ∃ g, ∀ i, R i g (g i) := by
  choose pick hpick using step
  let d : B := Classical.arbitrary B
  let next (i : ℕ) (b : ∀ j, j < i → B) := pick i (fun j => if h : j < i then b j h else d)
  let g (i : ℕ) := Nat.strongRecOn (motive := fun _ => B) i next
  refine ⟨g, ?_⟩
  intro i
  have he : g i = pick i (fun j => if h : j < i then g j else d) :=
    Nat.strongRecOn_eq next i
  rw [he]
  refine congr i _ _ _ ?_ (hpick i _)
  exact fun j hj => dif_pos hj

/-- The selected objects can also be demanded to begin beyond all
preceding finite constraints. -/
theorem history_late {B : Type} [Nonempty B] (need : B → ℕ) (start : ℕ → B → Prop)
    (mono : ∀ i j b, i ≤ j → start j b → start i b)
    (R : ℕ → (ℕ → B) → B → Prop)
    (step : ∀ i g k, ∃ b, R i g b ∧ start k b)
    (congr : ∀ i g h b, (∀ j, j < i → g j = h j) → R i g b → R i h b) :
    ∃ g, (∀ i, R i g (g i)) ∧ ∀ j i, j < i → start (need (g j)) (g i) := by
  let R' (i : ℕ) (g : ℕ → B) (b : B) :=
    R i g b ∧ ∀ j, j < i → start (need (g j)) b
  have hs (i : ℕ) (g : ℕ → B) : ∃ b, R' i g b := by
    obtain ⟨b,hb,hb'⟩ := step i g ((range i).sup (fun j => need (g j)))
    exact ⟨b,hb,fun j hj => mono _ _ _
      (Finset.le_sup (f := fun j => need (g j)) (mem_range.mpr hj)) hb'⟩
  have hc : ∀ i g h b, (∀ j, j < i → g j = h j) → R' i g b → R' i h b := by
    intro i g h b he hb
    exact ⟨congr i g h b he hb.1,fun j hj => he j hj ▸ hb.2 j hj⟩
  obtain ⟨g,hg⟩ := history R' hs hc
  exact ⟨g,fun i => (hg i).1,fun j i hji => (hg i).2 j hji⟩

/-- At most one summand may be larger than L. -/
theorem one_exception {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    {F : Finset ℕ} {a : ℕ → ℝ} (h : ∀ i ∈ F, a i ≤ B)
    (he : ∀ i ∈ F, ∀ j ∈ F, i < j → a i ≤ L ∨ a j ≤ L) :
    ∑ i ∈ F, a i ≤ (F.card : ℝ) * L + B := by
  by_cases hs : ∃ i ∈ F, L < a i
  · obtain ⟨i,hi,hbad⟩ := hs
    have hu (j : ℕ) (hj : j ∈ F) : a j ≤ L + if i = j then B else 0 := by
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl]
        exact (h i hi).trans (le_add_of_nonneg_left hL)
      rw [if_neg hij, add_zero]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (he i hi j hj hlt).resolve_left hbad.not_ge
      · exact (he j hj i hi hgt).resolve_right hbad.not_ge
    refine (sum_le_sum hu).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, if_pos hi]
  · push Not at hs
    exact (sum_le_sum hs).trans (by simpa using
      (le_add_of_nonneg_right hB : (F.card : ℝ)*L ≤ _))

theorem diagonal_le {s : Finset ℕ} {f x : ℕ → Vec} {a : ℝ}
    (hn : ∀ i ∈ s, 0 ≤ f i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, a ≤ act (f i) (x i)) :
    (s.card : ℝ) * a ≤ act (∑ i ∈ s, f i) (∑ i ∈ s, x i) := by
  rw [act_comm, map_sum]
  calc
    _ = ∑ _i ∈ s, a := by simp
    _ ≤ _ := sum_le_sum fun i hi => by
      rw [act_comm]
      exact (ha i hi).trans (act_mono (hn i hi) (single_le_sum hx hi))

theorem diagonal_scaled {t : ℕ} {f x : ℕ → Vec} {a : ℝ}
    (hn : ∀ i < cap t, 0 ≤ f i) (hx : ∀ i < cap t, 0 ≤ x i)
    (ha : ∀ i < cap t, a ≤ act (f i) (x i)) :
    a ≤ act ((W t)⁻¹ • ∑ i ∈ range (cap t), f i)
      ((W t / (cap t : ℝ)) • ∑ i ∈ range (cap t), x i) := by
  have hc : 0 < (cap t : ℝ) := by exact_mod_cast cap_pos t
  have hw := W_pos t
  rw [map_smul, smul_eq_mul, act_comm, map_smul, smul_eq_mul, act_comm]
  have h := diagonal_le (s := range (cap t)) (fun i hi => hn i (mem_range.mp hi))
    (fun i hi => hx i (mem_range.mp hi)) (fun i hi => ha i (mem_range.mp hi))
  rw [card_range] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hw.le)) (by positivity))
  exact le_of_eq (by field_simp)

end BL.Q8.Tree
end
