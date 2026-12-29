import Lean_Code.AB.Parents

/-! # Compactness of parent coefficients and uniform finite truncation -/

open Filter Topology Set

noncomputable section

namespace BL.AB

/-- A common point of the closures of all tails inherits every
closed inequality holding on a tail. -/
private theorem cluster {A : Set E} (hA : A.Nonempty) (hd : DirectedOn (· ≤ ·) A)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {K : Set Y} (hK : IsCompact K)
    (u : A → Y) (hu : ∀ a, u a ∈ K) :
    ∃ c ∈ K, ∀ a : A, ∀ B : Set Y, IsClosed B → (∀ b : A, a ≤ b → u b ∈ B) → c ∈ B := by
  let _ : Nonempty A := hA.to_subtype
  let T (a : A) := closure (u '' Ici a)
  have ht (a : A) : T a ⊆ K :=
    closure_minimal (image_subset_iff.mpr fun b _ => hu b) hK.isClosed
  have ha : Antitone T :=
    fun _ _ hab => closure_mono (image_mono (Ici_subset_Ici.mpr hab))
  have hdir : Directed (· ⊇ ·) T := by
    intro a b
    obtain ⟨d, hd', had, hbd⟩ := hd _ a.property _ b.property
    exact ⟨⟨d, hd'⟩, ha had, ha hbd⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
    (fun a => ⟨u a, subset_closure (mem_image_of_mem u self_mem_Ici)⟩)
    (fun a => hK.of_isClosed_subset isClosed_closure (ht a)) (fun _ => isClosed_closure)
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  refine ⟨c, ht a₀ (mem_iInter.mp hc a₀), fun a B hB hb => ?_⟩
  exact closure_minimal (image_subset_iff.mpr hb) hB (mem_iInter.mp hc a)

variable {L : ℝ} (hL : 1 < L)

include hL

theorem simultaneous {A : Set E} (hA : A.Nonempty) (hd : DirectedOn (· ≤ ·) A)
    (n : Level) (j : ℕ) {B : ℝ}
    (hb : ∀ b : A, ∃ l : Entries, cover n l b.val ∧ cost L n j l ≤ B) :
    ∃ c : Path → ℝ, (∀ t, 0 ≤ c t) ∧
      (∀ F : Finset Path, ∑ t ∈ F, c t * weight L n (j+1) t ≤ B) ∧
      ∀ a ∈ A, ∀ v : Code, ∀ η : ℝ, 0 < η →
        ∃ F : Finset Path, a (point n v) - η ≤ ∑ t ∈ F, c t * mark t v := by
  choose l hl hl' using hb
  let K := Icc (0 : Path → ℝ) (fun _ => B / D L n.val)
  have hk (b : A) : parent (l b) ∈ K := by
    refine ⟨fun t => parent_nn _ t, fun t => ?_⟩
    exact (parent_bound hL n j (l b) t).trans
      (div_le_div_of_nonneg_right (hl' b) (D_pos hL _).le)
  obtain ⟨c, hc, htail⟩ := cluster hA hd (show IsCompact K from isCompact_Icc) _ hk
  refine ⟨c, hc.1, ?_, ?_⟩
  · intro F
    obtain ⟨a, ha⟩ := hA
    apply htail ⟨a,ha⟩ {z | ∑ t ∈ F, z t * weight L n (j+1) t ≤ B}
    · exact isClosed_le (by fun_prop) continuous_const
    · exact fun b _ => (parent_cost hL n j (l b) F).trans (hl' b)
  · intro a ha v η hη
    obtain ⟨F, hF⟩ := finite_test n a v hη
    refine ⟨F, ?_⟩
    apply htail ⟨a,ha⟩ {z | a (point n v) - η ≤ ∑ t ∈ F, z t * mark t v}
    · exact isClosed_le continuous_const (by fun_prop)
    · exact fun b hab => hF b.val hab (l b) (hl b)

/-- A finite truncation controls every finite test at once. -/
theorem truncate (n : Level) (j : ℕ) {B : ℝ} (c : Path → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hb : ∀ F : Finset Path, ∑ t ∈ F, c t * weight L n (j+1) t ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset Path, ∀ (F : Finset Path) (v : Code),
      ∑ t ∈ F, c t * mark t v ≤ (∑ t ∈ P, c t * mark t v) + δ := by
  let mass (F : Finset Path) := ∑ t ∈ F, c t
  have hbd : BddAbove (range mass) := by
    refine ⟨B / D L n.val, ?_⟩
    rintro _ ⟨F, rfl⟩
    rw [le_div_iff₀ (D_pos hL _)]
    unfold mass
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
      (weight_min hL n (j+1) t) (hc t))).trans (hb F)
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup (range_nonempty mass)
    (sub_lt_self _ hδ)
  refine ⟨P, fun F v => ?_⟩
  have hu := le_csSup hbd (mem_range_self ((F \ P) ∪ P))
  unfold mass at hu hP
  rw [Finset.sum_union Finset.sdiff_disjoint] at hu
  rw [← Finset.sum_inter_add_sum_sdiff F P]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun t _ _ => mul_nonneg (hc t) (mark_nn _ _))
  · exact le_trans (Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (hc t) (mark_le t v))
      (by linarith)

end BL.AB
