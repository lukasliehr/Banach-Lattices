import Lean_Code.RK.Family

/-! # Truncation to finite coefficient supports -/

open Filter Topology Set Finset
noncomputable section
namespace BL.RK.Family

open Y
variable {C I : Type} (A : Family C I)

theorem core_sup {x y : Y C} (hx : x ∈ A.core) (hy : y ∈ A.core) : x ⊔ y ∈ A.core := by
  rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
  exact A.core.smul_mem _ (A.core.add_mem (A.core.add_mem hx hy)
    (A.core_abs (A.core.sub_mem hy hx)))

theorem core_inf {x y : Y C} (hx : x ∈ A.core) (hy : y ∈ A.core) : x ⊓ y ∈ A.core := by
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
  exact A.core.smul_mem _ (A.core.sub_mem (A.core.add_mem hx hy)
    (A.core_abs (A.core.sub_mem hy hx)))

theorem core_coeff {x : Y C} (hx : x ∈ A.core) :
    ∃ s : Finset I, ∀ i ∉ s, read (A.v i) x = 0 := by
  classical
  obtain ⟨u,hu,s,c,rfl⟩ := A.expand hx
  exact ⟨s,fun i hi => by rw [A.read_expansion u hu,if_neg hi]⟩

def trunc (s : Finset I) (x : Y C) : Y C := ∑ i ∈ s, read (A.v i) x • A.gen i

theorem core_trunc {x : Y C} (hx : x ∈ A.core) {s : Finset I}
    (hs : ∀ i ∉ s, read (A.v i) x = 0) : x - A.trunc s x ∈ U C := by
  classical
  obtain ⟨u,hu,t,c,rfl⟩ := A.expand hx
  have he : A.trunc s (u + ∑ j ∈ t, c j • A.gen j) = ∑ j ∈ t, c j • A.gen j := by
    unfold trunc
    rw [sum_subset (f := fun i => read (A.v i) (u + ∑ j ∈ t, c j • A.gen j) • A.gen i) (subset_union_left (s₁ := s) (s₂ := t)) (fun i _ hi => by rw [hs i hi,zero_smul])]
    simp only [A.read_expansion u hu t c,ite_smul,zero_smul]
    rw [← sum_filter]
    congr 1
    ext i
    simp
  rw [he,add_sub_cancel_right]
  exact hu

theorem mono_read {x y : Y C} (hx : x ∈ A.space) (hy : y ∈ A.space)
    (h : x ≤ y) (i : I) : read (A.v i) x ≤ read (A.v i) y := by
  have he := A.read_pos i (A.space.sub_mem hy hx) (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at he

theorem finite_interval {g x : Y C} (hg : g ∈ A.core) {s : Finset I}
    (hs : ∀ i ∉ s, read (A.v i) g = 0)
    (hx : x ∈ A.space) (hp : 0 ≤ x) (hb : x ≤ g) :
    x - A.trunc s x ∈ U C := by
  let f (z : Y C) := (z ⊔ 0) ⊓ g
  have hf : Continuous f := (continuous_id.sup continuous_const).inf continuous_const
  have hc : Continuous (fun z => f z - A.trunc s (f z)) := by
    unfold trunc
    fun_prop
  have h : f x - A.trunc s (f x) ∈ U C := by
    refine closure_minimal (s := (A.core : Set (Y C)))
      (t := (fun z => f z - A.trunc s (f z)) ⁻¹' (U C : Set (Y C)))
      ?_ (U_closed.preimage hc) hx
    intro z hz
    have hm : f z ∈ A.core := A.core_inf (A.core_sup hz (Submodule.zero_mem _)) hg
    apply A.core_trunc hm
    intro i hi
    have h₀ : 0 ≤ f z := le_inf le_sup_right (hp.trans hb)
    exact le_antisymm ((A.mono_read (A.core_space hm) (A.core_space hg) inf_le_right i).trans
      (hs _ hi).le) (A.read_pos i (A.core_space hm) h₀)
  simpa only [f,sup_eq_left.mpr hp,inf_eq_left.mpr hb] using h

theorem seq_approx {y : Y C} (hy : y ∈ A.space) (hp : 0 ≤ y) :
    ∃ g : ℕ → Y C, (∀ n, g n ∈ A.core) ∧ (∀ n, 0 ≤ g n) ∧ Tendsto g atTop (𝓝 y) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show y ∈ closure (A.core : Set (Y C)) from hy)
  exact ⟨fun n => u n ⊔ 0,fun n => A.core_sup (hu n) (Submodule.zero_mem _),
    fun _ => le_sup_right,by simpa only [sup_eq_left.mpr hp] using ht.sup_nhds (tendsto_const_nhds (x := (0 : Y C)))⟩

theorem interval_separable [Countable C] (a b : A.X) :
    TopologicalSpace.IsSeparable (Set.Icc a b) := by
  classical
  obtain ⟨g,hg,hpos,ht⟩ := A.seq_approx (A.space_abs (A.space.sub_mem b.property a.property))
    (abs_nonneg _)
  choose s hs using fun n => A.core_coeff (hg n)
  let S := (U C : Set (Y C)) ∪ ⋃ n, A.gen '' (s n : Set I)
  have hc : TopologicalSpace.IsSeparable S :=
    U_separable.union (.iUnion fun n => (((s n).finite_toSet).image _).isSeparable)
  let B := Submodule.span ℝ S
  have hsep : TopologicalSpace.IsSeparable (closure (B : Set (Y C))) :=
    TopologicalSpace.isSeparable_closure.mpr (hc.span (R := ℝ))
  have hi := (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ A.space)).isSeparable_preimage
    (hsep.image (continuous_const.add continuous_id : Continuous (fun x : Y C => a.val + x)))
  apply hi.mono
  rintro x ⟨hax,hxb⟩
  let z := x.val - a.val
  have hz : z ∈ A.space := A.space.sub_mem x.property a.property
  have hz₀ : 0 ≤ z := sub_nonneg.mpr hax
  have hz₁ : z ≤ |b.val - a.val| := (sub_le_sub_right (show x.val ≤ b.val from hxb) _).trans (le_abs_self _)
  refine ⟨z,?_,add_sub_cancel _ _⟩
  apply isClosed_closure.mem_of_tendsto
    (show Tendsto (fun n => z ⊓ g n) atTop (𝓝 z) from by
      simpa only [inf_eq_left.mpr hz₁] using (tendsto_const_nhds (x := z)).inf_nhds ht)
  refine Eventually.of_forall fun n => subset_closure ?_
  have hgm : z ⊓ g n ∈ A.space := (show A.X from ⟨z,hz⟩ ⊓ (⟨g n,A.core_space (hg n)⟩ : A.X)).property
  have hgp := hpos n
  have huv := A.finite_interval (hg n) (hs n) hgm (le_inf hz₀ hgp) inf_le_right
  have ha : z ⊓ g n - A.trunc (s n) (z ⊓ g n) ∈ B := Submodule.subset_span (Or.inl huv)
  have htr : A.trunc (s n) (z ⊓ g n) ∈ B := B.sum_mem fun i hi => B.smul_mem _
    (Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨n,_,hi,rfl⟩)))
  simpa only [sub_add_cancel,SetLike.mem_coe] using B.add_mem ha htr

theorem dominated (L : Y C →L[ℝ] ℝ) (hu : ∀ x ∈ U C, L x = 0)
    (x : ℕ → Y C) (y : Y C) (hx : ∀ n, x n ∈ A.space) (hy : y ∈ A.space)
    (h₀ : ∀ n, 0 ≤ x n) (hb : ∀ n, x n ≤ y)
    (hh : ∀ i, L (A.gen i) = 0 ∨ Tendsto (fun n => read (A.v i) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => L (x n)) atTop (𝓝 0) := by
  obtain ⟨g,hg,hp,ht⟩ := A.seq_approx hy ((h₀ 0).trans (hb 0))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have het := ((tendsto_const_nhds (x := y)).sub ht).norm.const_mul ‖L‖
  rw [sub_self,norm_zero,mul_zero] at het
  obtain ⟨k,hk⟩ := (het.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨s,hs⟩ := A.core_coeff (hg k)
  let z (n : ℕ) := x n ⊓ g k
  have hz (n) : z n ∈ A.space :=
    (show A.X from (⟨x n,hx n⟩ : A.X) ⊓ (⟨g k,A.core_space (hg k)⟩ : A.X)).property
  have hzp (n) : 0 ≤ z n := le_inf (h₀ n) (hp k)
  have heq (n) : L (z n) = ∑ i ∈ s, read (A.v i) (z n) * L (A.gen i) := by
    have h := hu _ (A.finite_interval (hg k) hs (hz n) (hzp n) inf_le_right)
    rw [map_sub,sub_eq_zero] at h
    rw [h]
    simp [trunc,map_sum]
  have hzt : Tendsto (fun n => L (z n)) atTop (𝓝 0) := by
    simp only [heq]
    convert tendsto_finsetSum (f := fun i n => read (A.v i) (z n) * L (A.gen i))
      (a := fun _ => 0) s (fun i _ => ?_) using 1
    · simp
    · rcases hh i with h | h
      · simp only [h,mul_zero]
        exact tendsto_const_nhds
      · have ht' : Tendsto (fun n => read (A.v i) (z n)) atTop (𝓝 0) :=
          squeeze_zero (fun n => A.read_pos i (hz n) (hzp n))
            (fun n => A.mono_read (hz n) (hx n) inf_le_left i) h
        simpa using ht'.mul_const (L (A.gen i))
  filter_upwards [Metric.tendsto_nhds.mp hzt (ε/2) (half_pos he)] with n hn
  have hle : ‖x n - z n‖ ≤ ‖y - g k‖ := by
    have h := norm_inf_sub_inf_le_norm y (g k) (x n)
    rw [inf_eq_right.mpr (hb n), inf_comm (g k)] at h
    exact h
  have hc : dist (L (x n)) (L (z n)) < ε / 2 := by
    rw [dist_eq_norm,← map_sub]
    exact (L.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt hk)
  exact (dist_triangle _ (L (z n)) _).trans_lt ((add_lt_add hc hn).trans_eq (add_halves ε))

end BL.RK.Family
