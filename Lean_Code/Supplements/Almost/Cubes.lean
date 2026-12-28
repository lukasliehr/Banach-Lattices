import Lean_Code.Supplements.Almost.Profile
import Lean_Code.AM.Blocks.Cover

/-!
# Finite cubes in the weighted range

Each of the finitely many free initial rows uses the inverse diagonal
to parametrize its first entry. The pattern coefficients in the
remaining rows need no change of scale.
-/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q1.Almost

open Model Cover

variable {N : ℕ} (w : Weight) (hN : 0 < N) (P : Patterns N)
  (s : Finset BL.Q5.Branch) (m : ℕ)

private def stretch (r : ℝ) : (Keys N s m → ℝ) →ₗ[ℝ] (Keys N s m → ℝ) where
  toFun x := Sum.elim
    (fun p => scale r (fun i : I N => x (.inl (p.1,i))) p.2)
    (fun p => x (.inr p))
  map_add' x y := by
    funext j
    rcases j with ⟨i,_|k⟩|j
    · change r * (x (.inl (i,none)) + y (.inl (i,none))) = _
      exact mul_add r _ _
    · rfl
    · rfl
  map_smul' c x := by
    funext j
    rcases j with ⟨i,_|k⟩|j
    · exact mul_left_comm r c (x (.inl (i,none)))
    · rfl
    · rfl

private theorem stretch_inv (x : Keys N s m → ℝ) :
    stretch s m w.a⁻¹ (stretch s m w.a x) = x := by
  funext j
  rcases j with ⟨i,k⟩|j
  · exact congrFun (inv_scale w (fun l : I N => x (.inl (i,l)))) k
  · rfl

private theorem table_early (x : Keys N s m → ℝ) (i : Fin m) :
    table P s m (stretch s m w.a⁻¹ x) i.val =
      scale w.a⁻¹ (fun k : I N => x (.inl (i,k))) := by
  rw [table, dif_pos i.isLt]
  rfl

private theorem table_late (h : Separate P s m) (x : Keys N s m → ℝ) (n : ℕ)
    (hn : m ≤ n) (ξ : ↥s) (hξ : n ∈ P.B ξ.val) :
    table P s m (stretch s m w.a⁻¹ x) n =
      A (P.s ξ.val n) (P.k ξ.val n) (fun i => x (.inr (ξ,i))) :=
  table_on P s m h _ n hn ξ hξ

include hN in
private theorem table_estimate (h : Separate P s m) (x : Keys N s m → ℝ) (n : ℕ) :
    ‖scale w.a (J (table P s m (stretch s m w.a⁻¹ x) n))‖ ≤ Real.sqrt 2 * ‖x‖ := by
  rcases lt_or_ge n m with hn | hn
  · rw [table_early w P s m x ⟨n,hn⟩]
    refine (finite_row w hN _).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x _
  by_cases hu : ∃ ξ : ↥s, n ∈ P.B ξ.val
  · obtain ⟨ξ,hξ⟩ := hu
    rw [table_late w P s m h x n hn ξ hξ]
    refine (pattern_row w _ _ _).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x _
  · push Not at hu
    rw [table, dif_neg (not_lt.mpr hn), sum_eq_zero
      (fun ξ _ => basisPattern_of_notMem P _ _ (hu ξ)), map_zero, map_zero, norm_zero]
    positivity

private theorem cube_estimate (h : Separate P s m) (x : Keys N s m → ℝ) :
    ‖x‖ ≤ ‖sample w hN P (cube P s m h (stretch s m w.a⁻¹ x))‖ ∧
    ‖sample w hN P (cube P s m h (stretch s m w.a⁻¹ x))‖ ≤ Real.sqrt 2 * ‖x‖ := by
  refine ⟨?_, row_upper w hN P _ _ (table_estimate w hN P s m h x)⟩
  refine (pi_norm_le_iff_of_nonneg (x := x)
    (norm_nonneg (sample w hN P (cube P s m h (stretch s m w.a⁻¹ x))))).mpr ?_
  rintro (⟨j,i⟩|⟨ξ,i⟩)
  · refine le_trans ?_ (row_lower w hN P _ j.val)
    change ‖x (.inl (j,i))‖ ≤ ‖scale w.a (J (table P s m (stretch s m w.a⁻¹ x) j.val))‖
    rw [table_early]
    exact (norm_le_pi_norm (fun k : I N => x (.inl (j,k))) i).trans (finite_row w hN _).1
  · obtain ⟨n,⟨hn,_⟩,hm⟩ := (P.recur ξ.val 0).exists_gt m
    refine le_trans ?_ (row_lower w hN P _ n)
    change ‖x (.inr (ξ,i))‖ ≤ ‖scale w.a (J (table P s m (stretch s m w.a⁻¹ x) n))‖
    rw [table_late w P s m h x n hm.le ξ hn]
    exact (norm_le_pi_norm (fun k : Fin 2 => x (.inr (ξ,k))) i).trans (pattern_row w _ _ _).1

private theorem common_labels (D : Finset (X P)) (hd : ∀ x ∈ D, x ∈ core P) :
    ∃ s : Finset BL.Q5.Branch, ∀ x ∈ D, HasTail P s x := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x D _ ih =>
    obtain ⟨s,hs⟩ := ih (fun y hy => hd _ (mem_insert_of_mem hy))
    obtain ⟨t,ht⟩ := hasTail P x (hd _ (mem_insert_self _ _))
    refine ⟨s ∪ t, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact HasTail.mono P ht subset_union_right
    · exact HasTail.mono P (hs _ hy) subset_union_left

/-- Finite subsets of the original dense span are covered with uniform
cube bounds in the image norm. -/
theorem finite_cube (D : Finset (X P)) (hd : ∀ x ∈ D, x ∈ core P) :
    ∃ (ι : Type) (_ : Fintype ι) (R : (ι → ℝ) →ₗ[ℝ] X P),
      (∀ a, ‖a‖ ≤ ‖sample w hN P (R a)‖ ∧ ‖sample w hN P (R a)‖ ≤ Real.sqrt 2 * ‖a‖) ∧
        ∀ x ∈ D, ∃ a, R a = x := by
  obtain ⟨s,hs⟩ := common_labels P D hd
  have hx (x : X P) (h : x ∈ D) : ∃ c : BL.Q5.Branch → Plane,
      ∀ᶠ n in atTop, x.val n = ∑ ξ ∈ s, basisPattern P ξ (c ξ) n := by
    obtain ⟨c,_,he⟩ := hs x h
    exact ⟨c,he⟩
  choose! c hgood using hx
  have hg : ∀ᶠ n in atTop, ∀ x ∈ D,
      x.val n = ∑ ξ ∈ s, basisPattern P ξ (c x ξ) n :=
    (eventually_all_finset D).mpr hgood
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((disjoint_tails P s).and hg)
  have hsep : Separate P s m := fun n hn => (hm n hn).1
  refine ⟨Keys N s m,inferInstance,(cube P s m hsep).comp (stretch s m w.a⁻¹),
    cube_estimate w hN P s m hsep,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := cube_covers P s m hsep x (c x) (fun n hn => (hm n hn).2 x hx)
  exact ⟨stretch s m w.a a, by rw [LinearMap.comp_apply, stretch_inv, ha]⟩

end BL.Q1.Almost
