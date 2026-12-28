import Lean_Code.Dyadic.Space.Consequences

/-! # Masks for an interval and its complement -/

open Filter Topology MeasureTheory Finset
open scoped BL Classical
noncomputable section
namespace BL.Q8.Spec
open Space

def Local (P : Spec) : Prop :=
  ∀ (x : P.Space) (i : Cell), cut (region_measurable i) x.val = 0 → x.b i = 0

def Chain (P : Spec) : Prop :=
  ∀ (B ε : ℝ), 0 < B → 0 < ε → ∃ N : ℕ,
    ∀ x : P.Space, ‖x‖ ≤ B → ∀ t : unitInterval, ∀ s : Finset Cell,
      (∀ i ∈ s, N ≤ i.1 ∧ t ∈ region i) → ∑ i ∈ s, x.b i ^ 2 ≤ ε

def inside (A : Set unitInterval) : Set Cell := {i | region i ⊆ A}

theorem opposite (A : Set unitInterval) : Disjoint (inside A) (inside Aᶜ) :=
  Set.disjoint_left.mpr fun i hi hu => hu (leftPoint_mem i) (hi (leftPoint_mem i))

variable {P : Spec}

/-- Multiplication by a measurable indicator, viewed on the function ideal. -/
def restrict (P : Spec) {A : Set unitInterval} (hA : MeasurableSet A) :
    P.Space →L[ℝ] P.Space :=
  LinearMap.mkContinuous
    { toFun := fun x => Space.mk P (cut hA x.val) (P.mem_mono x.member (cut_abs_le _ _))
      map_add' := fun x y => Space.ext (map_add (cut hA) x.val y.val)
      map_smul' := fun t x => Space.ext (map_smul (cut hA) t x.val) }
    1 fun x => by
      rw [one_mul]
      apply norm_le_norm_of_abs_le_abs
      exact cut_abs_le _ _

@[simp] theorem restrict_val {A : Set unitInterval} (hA : MeasurableSet A) (x : P.Space) :
    (P.restrict hA x).val = cut hA x.val := rfl

theorem restrict_band {A : Set unitInterval} (hA : MeasurableSet A) :
    IsBandProjection (P.restrict hA) where
  pos _ h := (cut_band hA).pos h
  le _ h := (cut_band hA).le h
  idem _ := Space.ext ((cut_band hA).idem _)

theorem restrict_compl {A : Set unitInterval} (hA : MeasurableSet A) (x : P.Space) :
    P.restrict hA.compl x = x - P.restrict hA x :=
  Space.ext (cut_compl hA _)

theorem local_cross (hl : P.Local) {A : Set unitInterval} (hA : MeasurableSet A)
    {x : P.Space} (hx : cut hA x.val = x.val) (c : Cell) (hc : c ∉ inside A)
    (hn : x.b c ≠ 0) : (region c ∩ A).Nonempty ∧ (region c ∩ Aᶜ).Nonempty := by
  constructor
  · by_contra he
    apply hn
    apply hl
    rw [← hx, cut_inter]
    apply Lp.ext
    filter_upwards [cut_ae ((region_measurable c).inter hA) x.val, Lp.coeFn_zero ℝ 1 μI]
      with t ht hz
    rw [ht,Set.indicator_of_notMem (fun h => he ⟨t,h⟩),hz]
    rfl
  · exact Set.not_subset.mp hc


theorem small_masks (hc : P.Chain) {x : ℕ → P.Space} (hb : ∃ B, ∀ n, ‖x n‖ ≤ B)
    (hx : CoordNull P.profile x) (A : ℕ → Set Cell) (u v : ℕ → unitInterval)
    (hs : ∀ n i, i ∉ A n → (x n).b i ≠ 0 → u n ∈ region i ∨ v n ∈ region i) :
    SmallOutside P.profile x A := by
  intro ε hε
  obtain ⟨B,hB⟩ := hb
  obtain ⟨N,hN⟩ := hc (|B|+1) ((ε/2)^2 / 2) (by positivity) (by positivity)
  have he := (hx.test (cells (range N))).eventually_lt_const
    (show (0:ℝ) < ε / 2 by positivity)
  filter_upwards [he] with n hn
  intro s h
  change test s (x n).b ≤ ε
  refine (test_split s (fun i => i.1 < N) _).trans ?_
  have h1 : test (s.filter (fun i => i.1 < N)) (x n).b ≤ ε / 2 :=
    (test_subset (fun c h => mem_cells.mpr (mem_range.mpr (mem_filter.mp h).2)) _).trans hn.le
  let t := s.filter (fun i => ¬i.1 < N)
  have h2 : test t (x n).b ≤ ε / 2 := by
    refine (sq_le_sq₀ (test_nonneg ..) (by positivity)).mp ?_
    rw [test_sq]
    refine le_trans (W_upper ..) ?_
    let F (i : Cell) := (x n).b i ^ 2
    have hu (w : unitInterval) : (∑ i ∈ t with w ∈ region i, F i) ≤ (ε/2)^2 / 2 := by
      apply hN (x n) ((hB n).trans (by linarith [le_abs_self B]))
      intro i hi
      obtain ⟨hit,hiw⟩ := mem_filter.mp hi
      exact ⟨le_of_not_gt (mem_filter.mp hit).2,hiw⟩
    have hsum : ∑ i ∈ t, F i ≤
        (∑ i ∈ t with u n ∈ region i, F i) + (∑ i ∈ t with v n ∈ region i, F i) := by
      rw [sum_filter (fun i => u n ∈ region i),sum_filter (fun i => v n ∈ region i),← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      by_cases hz : (x n).b i = 0
      · simp [F,hz]
      rcases hs n i (h i (mem_filter.mp hi).1) hz with hu | hv
      · rw [if_pos hu]
        apply le_add_of_nonneg_right
        split <;> simp [F, sq_nonneg]
      · rw [if_pos hv]
        apply le_add_of_nonneg_left
        split <;> simp [F, sq_nonneg]
    exact hsum.trans (by linarith only [hu (u n), hu (v n)])
  exact (add_le_add h1 h2).trans_eq (add_halves ε)


theorem supported_masks (hl : P.Local) (hc : P.Chain) {x : ℕ → P.Space}
    (hb : ∃ B, ∀ n, ‖x n‖ ≤ B) (hx : CoordNull P.profile x)
    (J : ℕ → Set unitInterval) (hm : ∀ n, MeasurableSet (J n))
    (ho : ∀ n, Set.OrdConnected (J n) ∨ Set.OrdConnected (J n)ᶜ)
    (hs : ∀ n, cut (hm n) (x n).val = (x n).val) :
    SmallOutside P.profile x (fun n => inside (J n)) := by
  let I (n : ℕ) := if Set.OrdConnected (J n) then J n else (J n)ᶜ
  apply small_masks hc hb hx _ (fun n => sInf (I n)) (fun n => sSup (I n))
  intro n i hi hn
  obtain ⟨h1,h2⟩ := local_cross hl (hm n) (hs n) i hi hn
  have he : i = branch (sInf (I n)) i.1 ∨ i = branch (sSup (I n)) i.1 := by
    unfold I
    split
    · exact crossing ‹_› h1 h2
    · refine crossing ((ho n).resolve_left ‹_›) h2 ?_
      simpa only [Set.sdiff_eq,compl_compl] using h1
  rcases he with he | he
  · exact Or.inl (he.symm ▸ mem_address i.1 (sInf (I n)))
  · exact Or.inr (he.symm ▸ mem_address i.1 (sSup (I n)))

theorem cut_separated (hr : P.Regular) (hl : P.Local) (hc : P.Chain) :
    CutSeparated (toL1 P) := by
  intro u v t hu hv hnu hnv heu hev
  obtain ⟨_,B,_,hB⟩ := hu
  obtain ⟨_,D,_,hD⟩ := hv
  have hb : ∃ M, ∀ i, ‖u i‖ ≤ M := ⟨_,fun i => (hB i).2⟩
  have hd : ∃ M, ∀ i, ‖v i‖ ≤ M := ⟨_,fun i => (hD i).2⟩
  have hu' := hr u hb hnu
  have hv' := hr v hd hnv
  let J (i : ℕ) := Set.Iic (t i)
  have hm (i) : MeasurableSet (J i) := measurableSet_Iic
  refine separated P.profile u v (fun i => inside (J i)) (fun i => inside (J i)ᶜ)
    ⟨_,_,‹_›,hB⟩ ⟨_,_,‹_›,hD⟩ hu' hv' ?_ ?_ (fun _ => opposite _)
  · exact supported_masks hl hc hb hu' J hm (fun _ => Or.inl inferInstance) heu
  · refine supported_masks hl hc hd hv' (fun i => (J i)ᶜ) (fun i => (hm i).compl)
      (fun i => Or.inr ?_) ?_
    · rw [compl_compl]
      exact Set.ordConnected_Iic
    · intro i
      rw [cut_compl (hm i), show cut (hm i) (v i).val = 0 from hev i, sub_zero]

end BL.Q8.Spec
