import Lean_Code.Dyadic.Bands.Continuity

/-! # Localization by pairwise comparisons and pasting signs -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- Select indices with very small pairwise overlaps by testing on each
of the finitely many preceding order intervals. -/
private theorem thin {φ : StrongDual ℝ Y} (hφ : StrictPositive φ) (hr : Q8.Reflexive Y)
    (x : ℕ → Y) (hp : ∀ i, 0 ≤ x i) (ht : Tendsto (fun i => φ (x i)) atTop (𝓝 0))
    (ε : ℕ → ℝ) (he : ∀ i, 0 < ε i) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i ≠ j →
      ‖x (g i) ⊓ x (g j)‖ ≤ ε i / 4 * (1/2 : ℝ)^j := by
  have ht' (k : ℕ) : Tendsto (fun i => ‖x k ⊓ x i‖) atTop (𝓝 0) := by
    refine hφ.order_null hr _ (x k) (fun _ => le_inf (hp _) (hp _)) (fun _ => inf_le_left) ?_
    exact squeeze_zero (fun i => dual_nonneg_iff.mp (dual_mono_iff.mp hφ.1) _
      (le_inf (hp _) (hp _))) (fun _ => hφ.1 inf_le_right) ht
  let d (i j : ℕ) := ε i / 4 * (1/2 : ℝ)^j
  have hd (i j) : 0 < d i j := by unfold d; have := he i; positivity
  let r (i : ℕ) (g : ℕ → ℕ) (k : ℕ) := ∀ j, j < i →
    ‖x (g j) ⊓ x k‖ ≤ min (d j i) (d i j)
  have st (i : ℕ) (g : ℕ → ℕ) (n : ℕ) : ∃ k, r i g k ∧ n ≤ k := by
    have hu : ∀ᶠ k in atTop, ∀ j ∈ range i, ‖x (g j) ⊓ x k‖ ≤ min (d j i) (d i j) :=
      (eventually_all_finset _).mpr fun j _ =>
        ((ht' (g j)).eventually (gt_mem_nhds (lt_min (hd j i) (hd i j)))).mono
          fun _ h => h.le
    obtain ⟨k,hk,hkn⟩ := (hu.and (eventually_ge_atTop n)).exists
    exact ⟨k,fun j hj => hk j (mem_range.mpr hj),hkn⟩
  have hc : ∀ i g h k, (∀ j, j < i → g j = h j) → r i g k → r i h k := by
    intro i g h k he hg j hj
    rw [← he j hj]
    exact hg j hj
  obtain ⟨g,hg,hmono⟩ := Q8.Tree.history_late Nat.succ (· ≤ ·)
    (fun _ _ _ a b => a.trans b) r st hc
  refine ⟨g,fun _ _ h => hmono _ _ h,?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact (hg j i h).trans (min_le_left _ _)
  rw [inf_comm]
  exact (hg i j h).trans (min_le_right _ _)

/-- The projection on which the second vector dominates the first. -/
private theorem compare (hc : IsDedekindComplete Y) {a b : Y} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    principalProj hc (b-a)⁺ a ≤ a ⊓ b ∧
    bandCompl (principalProj hc (b-a)⁺) b ≤ b ⊓ a := by
  let P := principalProj hc (b-a)⁺
  have hP : IsBandProjection P := principalProj_is _ _
  have hx : P (b-a) = (b-a)⁺ := principalProj_posPart hc _
  have hu : P a ≤ P b := sub_nonneg.mp (by rw [← map_sub, hx]; exact posPart_nonneg _)
  have hv : bandCompl P b ≤ bandCompl P a := sub_nonpos.mp (by
    rw [← map_sub, bandCompl_apply, hx]
    exact sub_nonpos.mpr (le_sup_left))
  exact ⟨le_inf (hP.le ha) (hu.trans (hP.le hb)),
    le_inf (hP.compl.le hb) (hv.trans (hP.compl.le ha))⟩

/-- At each pair of indices cut away the part where the other vector
dominates, assigning ties to the earlier index. -/
private theorem cut (hc : IsDedekindComplete Y) (a : ℕ → Y) (ha : ∀ i, 0 ≤ a i) :
    ∃ C : ℕ → ℕ → (Y →L[ℝ] Y), (∀ i j, IsBandProjection (C i j)) ∧
      (∀ i j, i ≠ j → ∀ x, C i j x + C j i x = x) ∧ (∀ i, C i i = 0) ∧
      ∀ i j, C i j (a i) ≤ a i ⊓ a j := by
  let P (i j : ℕ) := principalProj hc (a j - a i)⁺
  let C (i j : ℕ) := if i < j then P i j else if j < i then bandCompl (P j i) else 0
  have h (i j : ℕ) (hij : i < j) : C i j = P i j ∧ C j i = bandCompl (P i j) := by
    simp [C,hij,hij.not_gt]
  have hz (i) : C i i = 0 := by simp [C]
  have hs (i j) (hij : i < j) (x) : C i j x + C j i x = x := by
    rw [(h i j hij).1, (h i j hij).2, bandCompl_apply, add_sub_cancel]
  refine ⟨C,?_,?_,hz,?_⟩
  · intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [(h i j hij).1]; exact principalProj_is _ _
    · rw [hz]; exact IsBandProjection.zero
    · rw [(h j i hij).2]; exact (principalProj_is _ _).compl
  · intro i j hij x
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hs _ _ hlt _
    · exact (add_comm _ _).trans (hs _ _ hlt _)
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [(h i j hij).1]; exact (compare hc (ha i) (ha j)).1
  · rw [hz, zero_apply]; exact le_inf (ha _) (ha _)
  · rw [(h j i hij).2]; exact (compare hc (ha j) (ha i)).2


theorem localize_pos [CompleteSpace Y] {φ : StrongDual ℝ Y} (hφ : StrictPositive φ)
    (hr : Q8.Reflexive Y) (x : ℕ → Y) (hp : ∀ i, 0 ≤ x i)
    (ht : Tendsto (fun i => φ (x i)) atTop (𝓝 0)) (ε : ℕ → ℝ) (he : ∀ i, 0 < ε i) :
    ∃ (g : ℕ → ℕ) (B : ℕ → Y →L[ℝ] Y), StrictMono g ∧
      (∀ i, IsBandProjection (B i)) ∧ (∀ i j, i ≠ j → ∀ y, B i (B j y) = 0) ∧
      ∀ i, ∀ y : Y, |y| ≤ x (g i) → ‖bandCompl (B i) y‖ < ε i := by
  obtain ⟨g,hg,hb⟩ := thin hφ hr x hp ht ε he
  let hc := hr.dedekind
  let a := x ∘ g
  obtain ⟨C,hC,hadd,hzero,hle⟩ := cut hc a (fun _ => hp _)
  let L (i) := bandUnion hc (C i)
  let B (i) := bandCompl (L i)
  have hL (i) : IsBandProjection (L i) := bandUnion_is _ _
  have hB (i) : IsBandProjection (B i) := (hL i).compl
  have hz (i j : ℕ) (y) : B i (C i j y) = 0 := by
    change C i j y - L i (C i j y) = 0
    rw [((hC i j).range_le_iff (hL i)).mp (range_le_bandUnion hc (C i) j), sub_self]
  refine ⟨g,B,hg,hB,?_,?_⟩
  · intro i j hij y
    rw [← hadd i j hij y]
    rw [map_add, hz, add_zero, (hB i).commute (hB j), hz, map_zero]
  intro i y hy
  let v (j) := C i j (a i)
  have hv (j) : 0 ≤ v j := (hC i j).pos (hp _)
  have hb' (j) : ‖v j‖ ≤ ε i / 4 * (1/2 : ℝ)^j := by
    by_cases hij : i = j
    · subst j
      have := he i
      simp only [v,hzero,zero_apply,norm_zero]
      positivity
    exact (norm_le_norm_of_abs_le_abs ((abs_of_nonneg (hv j)).le.trans
      ((hle i j).trans (le_abs_self _)))).trans (hb i j hij)
  have hs := summable_geometric_two.mul_left (ε i / 4)
  have hs' : Summable v := Summable.of_norm_bounded hs hb'
  have hu : L i (a i) ≤ ∑' j, v j := by
    apply (bandUnion_isLUB hc (C i) (hC i) (hp (g i))).2
    rintro _ ⟨j,rfl⟩
    exact hs'.le_tsum j (fun k _ => hv k)
  have ha : |bandCompl (B i) y| ≤ |∑' j, v j| := by
    rw [← (hB i).compl.map_abs, bandCompl_apply, show B i = bandCompl (L i) from rfl,
      bandCompl_apply, sub_sub_cancel]
    exact ((hL i).mono hy).trans (hu.trans (le_abs_self _))
  refine (norm_le_norm_of_abs_le_abs ha).trans_lt ?_
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb' hs
  refine ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb' hs)).trans_lt ?_
  rw [tsum_mul_left, tsum_geometric_two]
  linarith [he i]

theorem localize [CompleteSpace Y] {φ : StrongDual ℝ Y} (hφ : StrictPositive φ)
    (hr : Q8.Reflexive Y) {ι : Type*} [Fintype ι] (y : ι → ℕ → Y)
    (ht : ∀ a, Tendsto (fun i => φ |y a i|) atTop (𝓝 0))
    (ε : ℕ → ℝ) (he : ∀ i, 0 < ε i) :
    ∃ (g : ℕ → ℕ) (B : ℕ → Y →L[ℝ] Y), StrictMono g ∧
      (∀ i, IsBandProjection (B i)) ∧ (∀ i j, i ≠ j → ∀ z, B i (B j z) = 0) ∧
      ∀ i a, ‖bandCompl (B i) (y a (g i))‖ < ε i := by
  let x (i : ℕ) := ∑ a, |y a i|
  have ht' : Tendsto (fun i => φ (x i)) atTop (𝓝 0) := by
    simp only [x,map_sum]
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun a _ => ht a)
  obtain ⟨g,B,hg,hB,ho,h⟩ := localize_pos hφ hr x
    (fun _ => sum_nonneg (fun _ _ => abs_nonneg _)) ht' ε he
  exact ⟨g,B,hg,hB,ho,fun i a => h i _ (single_le_sum (f := fun b => |y b (g i)|)
    (fun _ _ => abs_nonneg _) (mem_univ a))⟩

/-- A single sign agrees with arbitrarily prescribed signs on disjoint bands. -/
theorem paste (hc : IsDedekindComplete Y) {ι : Type*} [Nonempty ι]
    {B C : ι → Y →L[ℝ] Y} (hb : ∀ i, IsBandProjection (B i))
    (ho : ∀ i j, i ≠ j → ∀ z, B i (B j z) = 0)
    (hc' : ∀ i, IsBandProjection (C i)) :
    ∃ P : Y →L[ℝ] Y, IsBandProjection P ∧ ∀ i x, sign P (B i x) = sign (C i) (B i x) := by
  let D (i) := (B i).comp (C i)
  let P := bandUnion hc D
  have hd (i) : IsBandProjection (D i) := (hb i).comp (hc' i)
  have hpos (i) {x : Y} (hx : 0 ≤ x) : P (B i x) = C i (B i x) := by
    have hu := bandUnion_isLUB hc D hd ((hb i).pos hx)
    have he : D i (B i x) = C i (B i x) := by
      change B i (C i (B i x)) = _
      rw [(hb i).commute (hc' i), (hb i).idem]
    refine le_antisymm (hu.2 ?_) (he.ge.trans (hu.1 (Set.mem_range_self i)))
    rintro _ ⟨j,rfl⟩
    by_cases hij : j = i
    · subst j; exact he.le
    change B j (C j (B i x)) ≤ _
    rw [(hb j).commute (hc' j), ho j i hij, map_zero]
    exact (hc' i).pos ((hb i).pos hx)
  refine ⟨P,bandUnion_is _ _,?_⟩
  intro i x
  have hx : P (B i x) = C i (B i x) := by
    rw [← posPart_sub_negPart x]
    rw [map_sub,map_sub,hpos i (posPart_nonneg x), hpos i (negPart_nonneg x), map_sub]
  rw [sign_apply,sign_apply,hx]

omit [PosSMulMono ℝ Y] in
theorem pasted_bound {P C B : Y →L[ℝ] Y} (hp : IsBandProjection P)
    (hc : IsBandProjection C) (h : ∀ x, sign P (B x) = sign C (B x)) (x : Y) :
    ‖sign P x - sign C x‖ ≤ 2 * ‖bandCompl B x‖ := by
  calc
    _ = ‖sign P (bandCompl B x) - sign C (bandCompl B x)‖ := by
      rw [bandCompl_apply,map_sub,map_sub,h,sub_sub_sub_cancel_right]
    _ ≤ _ := by
      simpa only [sign_norm hp, sign_norm hc, two_mul] using
        norm_sub_le (sign P (bandCompl B x)) (sign C (bandCompl B x))

end BL.Q3
