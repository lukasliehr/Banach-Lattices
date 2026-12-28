import Lean_Code.Dyadic.Transfer.Tracks

/-! # Simultaneous selection of successive finite sets of cells -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8.Transfer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (P : Profile X) (x y : ℕ → X) (A B : ℕ → Set Cell)

/-- Once the old coordinates and the forbidden cells are small, take
enough new levels to control the rest by the individual tail estimate. -/
theorem late_cells (hx : CoordNull P x) (hA : SmallOutside P x A) (m : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ F : Finset Cell, (∀ c ∈ F, m ≤ c.1) ∧
      (∀ c ∈ F, c ∈ A i) ∧ Omitted P (x i) F ε := by
  have he : 0 < ε/3 := by positivity
  filter_upwards [(hx.test (cells (range m))).eventually_lt_const he,hA _ he] with i hi ha
  obtain ⟨k,hk⟩ := P.tail (x i) _ he
  let F := (cells (Ico m k)).filter (fun c => c ∈ A i)
  refine ⟨F,fun c hc => (mem_Ico.mp (mem_cells.mp (mem_filter.mp hc).1)).1,
    fun c hc => (mem_filter.mp hc).2,?_⟩
  intro t ht
  let t₁ := t.filter (fun c => c.1 < m)
  let t₂ := t.filter (fun c => ¬ c.1 < m)
  let t₃ := t₂.filter (fun c => k ≤ c.1)
  let t₄ := t₂.filter (fun c => ¬ k ≤ c.1)
  have he₁ : test t₁ (P.b (x i)) ≤ ε / 3 :=
    (test_subset (s := t₁) (t := cells (range m)) (fun c hc =>
      mem_cells.mpr (mem_range.mpr (mem_filter.mp hc).2)) _).trans hi.le
  have he₃ : test t₃ (P.b (x i)) ≤ ε / 3 := hk _ (fun c hc => (mem_filter.mp hc).2)
  have he₄ : test t₄ (P.b (x i)) ≤ ε / 3 := by
    apply ha
    intro c hc h'
    obtain ⟨hc,hl⟩ := mem_filter.mp hc
    obtain ⟨hc,hm⟩ := mem_filter.mp hc
    exact ht c hc (mem_filter.mpr ⟨mem_cells.mpr (mem_Ico.mpr
      ⟨le_of_not_gt hm,lt_of_not_ge hl⟩),h'⟩)
  refine (test_split t (fun c => c.1 < m) _).trans ?_
  have hmid := test_split t₂ (fun c => k ≤ c.1) (P.b (x i))
  change test t₂ (P.b (x i)) ≤ test t₃ (P.b (x i)) + test t₄ (P.b (x i)) at hmid
  change test t₁ (P.b (x i)) + test t₂ (P.b (x i)) ≤ ε
  linarith

private abbrev Step := ℕ × Finset Cell × Finset Cell

private def need (z : Step) := max (z.1+1) ((z.2.1 ∪ z.2.2).sup level + 1)

private def starts (m : ℕ) (z : Step) :=
  m ≤ z.1 ∧ ∀ c ∈ z.2.1 ∪ z.2.2, m ≤ c.1

theorem select_pair (hx : CoordNull P x) (hy : CoordNull P y)
    (hA : SmallOutside P x A) (hB : SmallOutside P y B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (g : ℕ → ℕ) (F G : ℕ → Finset Cell), StrictMono g ∧ Ordered (fun i => F i ∪ G i) ∧
      (∀ i, (∀ c ∈ F i, c ∈ A (g i)) ∧ Omitted P (x (g i)) (F i) (budget a i)) ∧
      ∀ i, (∀ c ∈ G i, c ∈ B (g i)) ∧ Omitted P (y (g i)) (G i) (budget b i) := by
  let R (i : ℕ) (_ : ℕ → Step) (z : Step) :=
    ((∀ c ∈ z.2.1, c ∈ A z.1) ∧ Omitted P (x z.1) z.2.1 (budget a i)) ∧
    ((∀ c ∈ z.2.2, c ∈ B z.1) ∧ Omitted P (y z.1) z.2.2 (budget b i))
  have hstep (i : ℕ) (w : ℕ → Step) (m : ℕ) : ∃ z, R i w z ∧ starts m z := by
    obtain ⟨l,hl,⟨F,hF,hF'⟩,G,hG,hG'⟩ := ((eventually_ge_atTop m).and
      ((late_cells P x A hx hA m _ (budget_pos ha i)).and
       (late_cells P y B hy hB m _ (budget_pos hb i)))).exists
    exact ⟨(l,F,G),⟨hF',hG'⟩,hl,fun c hc =>
      (mem_union.mp hc).elim (hF c) (hG c)⟩
  obtain ⟨z,hz,horder⟩ := Tree.history_late need starts
    (fun _ _ _ hij h => ⟨hij.trans h.1, fun c hc => hij.trans (h.2 c hc)⟩)
    R hstep (fun _ _ _ _ _ h => h)
  refine ⟨fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2,
    ?_,?_,fun i => (hz i).1,fun i => (hz i).2⟩
  · intro i j hij
    exact le_trans (le_max_left ..) (horder i j hij).1
  · intro i j hij c hc d hd
    exact lt_of_le_of_lt (Finset.le_sup (f := level) hc)
      (le_trans (le_max_right ..) ((horder i j hij).2 d hd))

end BL.Q8.Transfer
end
