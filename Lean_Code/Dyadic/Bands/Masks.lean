import Lean_Code.Dyadic.Bands.Tree

/-! # The incompatible masks at a nested sequence of dyadic cells -/

open Filter Topology MeasureTheory Finset
open scoped BL
noncomputable section

namespace BL.Q3
open Q8 Q8.Spec Q8.Spec.Space
variable {P : Spec}

theorem low_cut (hl : P.Local) (i : Cell) (x : P.Space) {c : Cell}
    (hc : c ∈ inside (region i)) : x.b c ≤ (cellOp P i x).b c := by
  have he : (x - cellOp P i x).b c = 0 := by
    apply hl
    rw [val_sub,map_sub,cellOp,restrict_val,cut_inter,sub_eq_zero]
    congr 2
    exact (Set.inter_eq_left.mpr hc).symm
  have hu := b_add (x - cellOp P i x) (cellOp P i x) c
  rw [sub_add_cancel,he,zero_add] at hu
  exact hu

theorem test_replace (s : Finset Cell) (x y : P.Space) :
    test s x.b ≤ ‖x - y‖ + test s y.b := by
  have h := test_add s (P.profile.b x - P.profile.b y) (P.profile.b y)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (P.profile.test_sub x y s) le_rfl)

def lowMask (i : Cell) (m : ℕ) := inside (region i) ∩ {c : Cell | c.1 < m}

theorem first_mask (hl : P.Local) (hc : P.Chain) {I : ℕ → Cell} {x : ℕ → P.Space}
    (hx : ∀ i, ‖x i‖ = 1) (hs : ∀ i, cellOp P (I i) (x i) = x i)
    (hn : CoordNull P.profile x) {m : ℕ → ℕ}
    (ht : ∀ i, ∀ s : Finset Cell, (∀ c ∈ s, m i ≤ c.1) →
      test s (x i).b ≤ (1/2:ℝ)^i) :
    SmallOutside P.profile x (fun i => lowMask (I i) (m i)) := by
  have h := supported_masks hl hc ⟨1,fun i => (hx i).le⟩ hn
    (fun i => region (I i)) (fun _ => region_measurable _)
    (fun _ => .inl (region_connected _)) (fun i => congrArg Space.val (hs i))
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),
    summable_geometric_two.tendsto_atTop_zero.eventually_lt_const (half_pos hε)] with i hi hd
  intro s hs
  refine (test_split s (fun c => c.1 < m i) _).trans ?_
  have hu := hi (s.filter (fun c => c.1 < m i)) (fun c hmem hc =>
    hs c (mem_filter.mp hmem).1 ⟨hc,(mem_filter.mp hmem).2⟩)
  have hv := ht i (s.filter (fun c => ¬c.1 < m i)) (fun _ hm =>
    le_of_not_gt (mem_filter.mp hm).2)
  exact (add_le_add hu (hv.trans hd.le)).trans_eq (add_halves ε)

theorem second_mask (hl : P.Local) {I : ℕ → Cell} {y : ℕ → P.Space} {m : ℕ → ℕ}
    (ht : Tendsto (fun i => test (cells (range (m i))) (cellOp P (I i) (y i)).b)
      atTop (𝓝 0)) :
    SmallOutside P.profile y (fun i => (lowMask (I i) (m i))ᶜ) := by
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with i hi
  intro s hs
  have hm (c) (h : c ∈ s) : c ∈ lowMask (I i) (m i) :=
    by_contra fun hn => hs c h hn
  refine le_trans (test_mono ?_ ?_) hi.le
  · intro c hc
    exact mem_cells.mpr (mem_range.mpr (hm c hc).2)
  intro c hc
  change |(y i).b c| ≤ _
  rw [abs_of_nonneg (b_nn _ _),abs_of_nonneg (b_nn _ _)]
  exact low_cut hl _ _ (hm c hc).1

private theorem compare_operator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) (x : ℕ → X) : Compare (T ∘ x) x := by
  refine ⟨‖T‖,norm_nonneg _,?_⟩
  intro s c
  simpa only [map_sum,map_smul,Function.comp_apply] using T.le_opNorm (∑ i ∈ s, c i • x i)

/-- The same involution must compare the original sequence with its
image in both directions. The incompatible masks preclude this. -/
theorem mask_contradiction (hr : P.Regular) (hl : P.Local) (hc : P.Chain)
    {I : ℕ → Cell} {x : ℕ → P.Space} (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∀ i, cellOp P (I i) (x i) = x i) (hn : CoordNull P.profile x)
    {m : ℕ → ℕ} (ht : ∀ i, ∀ s : Finset Cell, (∀ c ∈ s, m i ≤ c.1) →
      test s (x i).b ≤ (1/2:ℝ)^i) (T : P.Space →L[ℝ] P.Space)
    (hinv : ∀ x, T (T x) = x)
    (hu : Tendsto (fun i => test (cells (range (m i))) (cellOp P (I i) (T (x i))).b)
      atTop (𝓝 0)) : False := by
  have hu' : Semi (T ∘ x) := by
    refine ⟨1/(‖T‖+1),‖T‖,by positivity,?_⟩
    intro i
    have hh := T.le_opNorm (T (x i))
    rw [hinv,hx] at hh
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,(T.le_opNorm _).trans_eq (by rw [hx,mul_one])⟩
    change 1 ≤ ‖T (x i)‖ * _
    linarith [norm_nonneg (T (x i))]
  have hv := stable hr T x ⟨1,fun i => (hx i).le⟩ hn
  apply separated P.profile x (T ∘ x) _ _ ⟨1,1,zero_lt_one,fun i => ⟨(hx i).ge,(hx i).le⟩⟩
    hu' hn hv (first_mask hl hc hx hs hn ht) (second_mask (y := T ∘ x) (I := I) (m := m) hl hu)
    (fun i => disjoint_compl_right)
  have he : T ∘ (T ∘ x) = x := funext (fun i => hinv _)
  exact ⟨by simpa only [he] using compare_operator T (T ∘ x),compare_operator T x⟩

end BL.Q3
