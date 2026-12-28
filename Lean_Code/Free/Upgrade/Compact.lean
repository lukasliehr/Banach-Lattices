import Lean_Code.Free.WCG

/-!
# Compact generation from countably many families

The scaling depends both on the family index and on the norm of the
individual vector. Thus no uniform bound on the families is necessary.
-/

open Filter Topology Set

noncomputable section

namespace BL.F1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every functional has only finitely many values of modulus above
each positive threshold. -/
def OffFinite (S : Set X) : Prop :=
  ∀ (f : X →L[ℝ] ℝ) (ε : ℝ), 0 < ε → {x : X | x ∈ S ∧ ε ≤ |f x|}.Finite

theorem OffFinite.compact {S : Set X} (h : OffFinite S) :
    IsCompact (toWeakSpace ℝ X '' insert 0 S) := by
  let v : S → WeakSpace ℝ X := fun x => toWeakSpace ℝ X x
  have hinj : Function.Injective (topDualPairing ℝ X).flip := by
    intro x y he
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    exact fun f => DFunLike.congr_fun he f
  have ht : Tendsto v cofinite (𝓝 (toWeakSpace ℝ X 0)) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).mpr ?_
    intro f
    change Tendsto (fun x : S => f x) cofinite (𝓝 (f 0))
    rw [map_zero]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply eventually_cofinite.mpr
    refine ((h f ε hε).preimage (f := (Subtype.val : S → X)) Subtype.val_injective.injOn).subset ?_
    intro x hx
    refine ⟨x.property, ?_⟩
    simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] using hx
  have him : toWeakSpace ℝ X '' S = range v := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => ⟨⟨y, hy⟩, hxy⟩, fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩⟩
  rw [Set.image_insert_eq, him]
  exact ht.isCompact_insert_range_of_cofinite

namespace Upgrade

def weight (n : ℕ) (x : X) : ℝ := (1 / ((n : ℝ) + 1)) / (1 + ‖x‖)

omit [NormedSpace ℝ X] in
theorem weight_pos (n : ℕ) (x : X) : 0 < weight n x := by unfold weight; positivity

omit [NormedSpace ℝ X] in
theorem weight_le (n : ℕ) (x : X) : weight n x ≤ 1 := by
  have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by simp)
  unfold weight
  rw [div_le_iff₀ (by positivity), one_mul]
  exact h.trans (le_add_of_nonneg_right (norm_nonneg _))

def rescale (n : ℕ) (x : X) : X := weight n x • x

theorem rescale_norm (n : ℕ) (x : X) : ‖rescale n x‖ ≤ 1 / ((n : ℝ) + 1) := by
  rw [rescale, norm_smul, Real.norm_of_nonneg (weight_pos n x).le, weight,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

def combined (G : ℕ → Set X) : Set X := insert 0 (⋃ n, rescale n '' G n)

theorem mem_of_combined {G : ℕ → Set X} {S : Submodule ℝ X}
    (h : combined G ⊆ S) (n : ℕ) (x : X) (hx : x ∈ G n) : x ∈ S := by
  have hmem : rescale n x ∈ S := h (Or.inr (mem_iUnion.mpr ⟨n, x, hx, rfl⟩))
  have hs := S.smul_mem (weight n x)⁻¹ hmem
  rwa [rescale, inv_smul_smul₀ (weight_pos n x).ne'] at hs

theorem combined_null {G : ℕ → Set X} (h : ∀ n, OffFinite (G n)) :
    OffFinite (combined G) := by
  intro f ε hε
  have ht : Tendsto (fun n : ℕ => ‖f‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := ‖f‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  have he : (⋃ n ∈ Iio N, rescale n '' {x : X | x ∈ G n ∧ ε ≤ |f x|}).Finite :=
    (Set.finite_Iio N).biUnion fun n _ => (h n f ε hε).image _
  apply he.subset
  rintro y ⟨hy, hfy⟩
  rcases hy with rfl | hy
  · simp [hε.not_ge] at hfy
  obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
  have hn : n < N := by
    by_contra! hge
    have hu : |f (rescale n x)| ≤ ‖f‖ * (1 / ((n : ℝ) + 1)) := by
      rw [← Real.norm_eq_abs]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rescale_norm n x) (norm_nonneg _))
    exact (hN n hge).not_ge (hfy.trans hu)
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, x, ⟨hx, hfy.trans ?_⟩, rfl⟩⟩
  rw [rescale, map_smul, smul_eq_mul, abs_mul, abs_of_pos (weight_pos _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (weight_le n x)

end Upgrade

/-- Countably many weakly null families with jointly dense linear span
give a single weakly compact generating set. -/
theorem wcg_of_null_sets {ι : Type*} [Countable ι] [Nonempty ι]
    (G : ι → Set X) (h : ∀ i, OffFinite (G i))
    (hgen : Dense ((Submodule.span ℝ (⋃ i, G i)) : Set X)) :
    WCG X := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let H := Upgrade.combined (G ∘ e)
  have hH : OffFinite H := Upgrade.combined_null fun n => h (e n)
  refine ⟨insert 0 H, hH.compact, hgen.mono ?_⟩
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨n, rfl⟩ := he i
  exact Upgrade.mem_of_combined (G := G ∘ e) (fun _ hz => Submodule.subset_span (Or.inr hz)) n x hi

end BL.F1
