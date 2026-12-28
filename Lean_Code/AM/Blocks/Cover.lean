import Lean_Code.AM.Blocks.Tail
import Lean_Code.AM.Cubes.Defs

/-! # Finite coordinates and independent pattern parameters give local cubes -/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q1
namespace Cover

variable {N : ℕ} (P : Patterns N) (s : Finset BL.Q5.Branch) (m : ℕ)

abbrev Keys (N : ℕ) (s : Finset BL.Q5.Branch) (m : ℕ) :=
  (Fin m × I N) ⊕ (↥s × Fin 2)

def Separate : Prop :=
  ∀ n ≥ m, ∀ ξ ∈ s, ∀ η ∈ s, n ∈ P.B ξ → n ∈ P.B η → ξ = η

private def coeff (a : Keys N s m → ℝ) (ξ : ↥s) : Plane :=
  fun i => a (.inr (ξ,i))

/-- The first m rows are copied verbatim. Later rows are read from
the parameters of the active patterns. -/
def table (a : Keys N s m → ℝ) (n : ℕ) : V N :=
  if h : n < m then fun i => a (.inl (⟨n,h⟩, i))
  else ∑ ξ : ↥s, basisPattern P ξ.val (coeff s m a ξ) n

theorem table_on (h : Separate P s m) (a : Keys N s m → ℝ) (n : ℕ) (hn : m ≤ n)
    (ξ : ↥s) (hξ : n ∈ P.B ξ.val) :
    table P s m a n = A (P.s ξ.val n) (P.k ξ.val n) (coeff s m a ξ) := by
  rw [table, dif_neg (not_lt.mpr hn), sum_eq_single_of_mem ξ (mem_univ _)]
  · exact basisPattern_of_mem P _ _ hξ
  · intro η _ hne
    exact basisPattern_of_notMem P _ _ (fun hη => hne
      (Subtype.ext (h _ hn η.val η.property ξ.val ξ.property hη hξ)))

theorem table_bound (h : Separate P s m) (a : Keys N s m → ℝ) (n : ℕ) :
    ‖table P s m a n‖ ≤ Real.sqrt 2 * ‖a‖ := by
  rcases lt_or_ge n m with hn | hn
  · rw [table, dif_pos hn]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num)))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm a _
  · by_cases hu : ∃ ξ : ↥s, n ∈ P.B ξ.val
    · obtain ⟨ξ,hξ⟩ := hu
      rw [table_on P s m h a n hn ξ hξ]
      refine (norm_A_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm a _
    · push Not at hu
      rw [table, dif_neg (not_lt.mpr hn), sum_eq_zero
        (fun ξ _ => basisPattern_of_notMem P _ _ (hu ξ)), norm_zero]
      positivity

def assemble (h : Separate P s m) (a : Keys N s m → ℝ) : Ambient N :=
  BoundedContinuousFunction.ofNormedAddCommGroup (table P s m a)
    continuous_of_discreteTopology _ (table_bound P s m h a)

theorem assemble_mem (h : Separate P s m) (a : Keys N s m → ℝ) :
    assemble P s m h a ∈ carrier P := by
  let y := ∑ ξ : ↥s, basisPattern P ξ.val (coeff s m a ξ)
  have hy : y ∈ carrier P := (raw P).le_topologicalClosure
    ((raw P).sum_mem fun _ _ => pattern_raw P _ _)
  have hfin : (Function.support ⇑(assemble P s m h a - y)).Finite := by
    apply (Set.finite_Iio m).subset
    intro n hn
    by_contra hnm
    apply hn
    change table P s m a n - y n = 0
    rw [table, dif_neg (show ¬ n < m from hnm), sub_eq_zero]
    exact (BoundedContinuousFunction.sum_apply _ _ _).symm
  have hm := mem_of_finite P _ hfin
  simpa only [sub_add_cancel] using (carrier P).add_mem hm hy

def cube (h : Separate P s m) : (Keys N s m → ℝ) →ₗ[ℝ] X P where
  toFun a := ⟨assemble P s m h a, assemble_mem P s m h a⟩
  map_add' a b := by
    apply X_ext
    intro n
    change table P s m (a+b) n = table P s m a n + table P s m b n
    by_cases hn : n < m
    · rw [table, table, table, dif_pos hn, dif_pos hn, dif_pos hn]
      rfl
    · have hcoeff (ξ : ↥s) : coeff s m (a+b) ξ = coeff s m a ξ + coeff s m b ξ := rfl
      simp only [table, dif_neg hn, hcoeff, basisPattern_add,
        BoundedContinuousFunction.add_apply, sum_add_distrib]
  map_smul' c a := by
    apply X_ext
    intro n
    change table P s m (c • a) n = c • table P s m a n
    by_cases hn : n < m
    · rw [table, table, dif_pos hn, dif_pos hn]
      rfl
    · have hcoeff (ξ : ↥s) : coeff s m (c • a) ξ = c • coeff s m a ξ := rfl
      simp only [table, dif_neg hn, hcoeff, basisPattern_smul,
        BoundedContinuousFunction.smul_apply, Finset.smul_sum]


theorem cube_bound (h : Separate P s m) (a : Keys N s m → ℝ) :
    ‖a‖ ≤ ‖cube P s m h a‖ ∧ ‖cube P s m h a‖ ≤ Real.sqrt 2 * ‖a‖ := by
  refine ⟨?_, (norm_le_iff P _ _).mpr (table_bound P s m h a)⟩
  refine (pi_norm_le_iff_of_nonneg (x := a) (norm_nonneg (cube P s m h a))).mpr ?_
  rintro (⟨j,i⟩ | ⟨ξ,i⟩)
  · have hh := apply_le_norm P (cube P s m h a) j.val
    change ‖table P s m a j.val‖ ≤ ‖cube P s m h a‖ at hh
    rw [table, dif_pos j.isLt] at hh
    exact (norm_le_pi_norm (fun k : I N => a (.inl (j,k))) i).trans hh
  · obtain ⟨n,⟨hn,hzero⟩,hm⟩ := (P.recur ξ.val 0).exists_gt m
    have hh := apply_le_norm P (cube P s m h a) n
    change ‖table P s m a n‖ ≤ ‖cube P s m h a‖ at hh
    rw [table_on P s m h a n hm.le ξ hn, hzero] at hh
    exact (norm_le_pi_norm (coeff s m a ξ) i).trans ((le_norm_A_zero _ _).trans hh)

theorem cube_covers (h : Separate P s m) (x : X P)
    (c : BL.Q5.Branch → Plane)
    (hx : ∀ n ≥ m, x.val n = ∑ ξ ∈ s, basisPattern P ξ (c ξ) n) :
    ∃ a : Keys N s m → ℝ, cube P s m h a = x := by
  let a : Keys N s m → ℝ := Sum.elim (fun p => x.val p.1.val p.2)
    (fun p => c p.1.val p.2)
  refine ⟨a, X_ext P ?_⟩
  intro n
  change table P s m a n = x.val n
  rw [table]
  split
  · rfl
  · next hn =>
      rw [hx n (le_of_not_gt hn), univ_eq_attach]
      exact sum_attach s (fun ξ => basisPattern P ξ (c ξ) n)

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

/-- All members of a finite subset of the dense span lie in one copy
of a finite cube. The empty set is allowed. -/
theorem finite_cube (D : Finset (X P)) (hd : ∀ x ∈ D, x ∈ core P) :
    ∃ (ι : Type) (_ : Fintype ι) (R : (ι → ℝ) →ₗ[ℝ] X P),
      (∀ a, ‖a‖ ≤ ‖R a‖ ∧ ‖R a‖ ≤ Real.sqrt 2 * ‖a‖) ∧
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
  refine ⟨Keys N s m,inferInstance,cube P s m hsep,cube_bound P s m hsep,?_⟩
  exact fun x hx => cube_covers P s m hsep x (c x) (fun n hn => (hm n hn).2 x hx)

end Cover

variable {N : ℕ} (P : Patterns N)

theorem approxCubes : ApproxCubes (X P) :=
  approximate_of_dense_cubes (generator_dense P) (Cover.finite_cube P)

theorem cubes (s : Finset (X P)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (R : (Fin m → ℝ) →ₗ[ℝ] X P),
      (∀ a, ‖a‖ ≤ ‖R a‖ ∧ ‖R a‖ ≤ Real.sqrt 2 * ‖a‖) ∧
      ∀ x ∈ s, ∃ a, ‖x - R a‖ < ε :=
  approxCubes P s ε hε

end BL.Q1
end
