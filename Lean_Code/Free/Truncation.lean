import Lean_Code.Free.Tree.Blocks
import Lean_Code.Core.Order
import Lean_Code.Core.Signs
import Lean_Code.Free.Upgrade.Majorant

/-!
# Positive generators for the tree example

A single family of formulas treats the nonzero coordinates and the zeroth
coordinate together. The tail subtracted inside the positive part is harmless
on the former and cancels either of the two tests on the latter.
-/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace BL.F1
namespace Tree

def axis (r : ℕ) (b : Bool) : Block :=
  lp.single 2 r (if b then -1 else 1)

def term (r : ℕ) : Block := lp.single 2 r ((1/2 : ℝ) ^ r)

def tail (N : ℕ) : Block := ∑' n : ℕ, term (n + (N+1))

theorem tail_lim : Tendsto tail atTop (𝓝 0) :=
  (tendsto_sum_nat_add term).comp (tendsto_add_atTop_nat 1)

theorem term_summable : Summable term := by
  apply Summable.of_norm
  have he (n : ℕ) : ‖term n‖ = (1/2 : ℝ) ^ n := by
    rw [term, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [he]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem tail_apply (N r : ℕ) :
    tail N r = if N < r then (1/2 : ℝ) ^ r else 0 := by
  let L : Block →L[ℝ] ℝ := lp.evalCLM ℝ _ 2 r
  change L (∑' n : ℕ, term (n + (N+1))) = _
  rw [L.map_tsum ((summable_nat_add_iff (N+1)).mpr term_summable)]
  split
  next h =>
    rw [tsum_eq_single (r - (N+1))]
    · rw [Nat.sub_add_cancel (by omega : N + 1 ≤ r)]
      exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 r _
    · intro n hn
      exact lp.single_apply_ne 2 _ _ (by omega : r ≠ n + (N+1))
  next h =>
    have hzero (n : ℕ) : L (term (n + (N + 1))) = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 _ _ (by omega : r ≠ n + (N+1))
    simp [hzero]

theorem kernel_choice (N r k : ℕ) (hk : 2 * (N + r) ≤ k) (b : Bool) :
    d k (axis r b) = 0 ∨ d k (axis r b - tail N) = 0 ∨ d k (axis r b + tail N) = 0 := by
  have h₁ : k / 2 + 1 ≠ r := by omega
  have h₂ : N < k / 2 + 1 := by omega
  have ht : d k (tail N) = (1/2 : ℝ) ^ (k/2+1) := by
    rw [d_apply, tail_apply, if_pos h₂, tail_apply, if_neg (Nat.not_lt_zero _)]
    ring
  rw [map_sub, map_add, ht, d_apply, axis, lp.single_apply_ne _ _ _ h₁]
  by_cases hr : 0 = r
  · subst r
    rw [lp.single_apply_self]
    cases b <;> by_cases he : k % 2 = 0 <;> simp [he]
  · left
    rw [lp.single_apply_ne _ _ _ hr]
    ring

/-- A fixed finite level, coordinate, sign, and prefix. -/
abbrev Tag := Σ r : ℕ, Σ N : ℕ, Bool × (Fin (2 * (N + r)) → ℕ)

def tag (γ : Branch) (r N : ℕ) (b : Bool) : Tag :=
  ⟨r, N, b, fun i => γ i⟩

def same (t : Tag) (γ : Branch) : Prop :=
  ∀ i : Fin (2 * (t.2.1 + t.1)), γ i = t.2.2.2 i

theorem same_tag (γ : Branch) (r N : ℕ) (b : Bool) : same (tag γ r N b) γ :=
  fun _ => rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

def gen (T : E →L[ℝ] X) (t : Tag) (γ : Branch) : X :=
  (T (J γ (axis t.1 t.2.2.1)) - |T (J γ (tail t.2.1))|)⁺

def family (T : E →L[ℝ] X) (t : Tag) : Set X :=
  gen T t '' {γ | same t γ}

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem gen_pos (T : E →L[ℝ] X) (t : Tag) (γ : Branch) : 0 ≤ gen T t γ := posPart_nonneg _

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem gen_dom (T : E →L[ℝ] X) (t : Tag) (γ : Branch) (v : Block)
    (h : v = axis t.1 t.2.2.1 ∨ v = axis t.1 t.2.2.1 - tail t.2.1 ∨
      v = axis t.1 t.2.2.1 + tail t.2.1) :
    |gen T t γ| ≤ |T (J γ v)| := by
  rw [abs_of_nonneg (gen_pos _ _ _), gen, posPart_def]
  refine sup_le ?_ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  rcases h with rfl|rfl|rfl
  · exact sub_le_self _ (abs_nonneg _)
  · rw [map_sub, map_sub]
    exact sub_le_sub_left (le_abs_self _) _
  · rw [map_add, map_add, sub_eq_add_neg]
    exact add_le_add_right (by rw [neg_le]; exact neg_le_abs _) _

omit [PosSMulMono ℝ X] in
theorem gen_lim (T : E →L[ℝ] X) (γ : Branch) (r : ℕ) (b : Bool) :
    Tendsto (fun N => gen T (tag γ r N b) γ) atTop (𝓝 (T (J γ (axis r b)))⁺) := by
  have ht := ((T.comp (J γ)).continuous.tendsto 0).comp tail_lim
  have hz : Tendsto (fun N => |T (J γ (tail N))|) atTop (𝓝 0) := by
    simpa only [abs, map_zero, neg_zero, sup_idem, ContinuousLinearMap.comp_apply, Function.comp_def] using ht.sup_nhds ht.neg
  simpa only [gen, tag, Function.comp_def, sub_zero] using continuous_posPart.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := T (J γ (axis r b)))).sub hz)

omit [PosSMulMono ℝ X] in
theorem contains_axes (T : E →L[ℝ] X) (D : Submodule ℝ X) (hc : IsClosed (D : Set X))
    (hf : ∀ t, ∀ x ∈ family T t, x ∈ D) (γ : Branch) (r : ℕ) (a : ℝ) :
    T (J γ (lp.single 2 r a)) ∈ D := by
  have hh (b : Bool) : (T (J γ (axis r b)))⁺ ∈ D := by
    refine hc.mem_of_tendsto (gen_lim T γ r b) (Eventually.of_forall fun N => ?_)
    exact hf _ _ ⟨γ, same_tag γ r N b, rfl⟩
  have hm : axis r true = -axis r false := by simp [axis]
  have h := D.sub_mem (hh false) (hh true)
  rw [hm, map_neg, map_neg, posPart_neg, posPart_sub_negPart] at h
  have hs : (lp.single 2 r a : Block) = a • axis r false := by
    simpa [axis] using lp.single_smul (E := fun _ : ℕ => ℝ) 2 r a (1 : ℝ)
  rw [hs, map_smul, map_smul]
  exact D.smul_mem a h

omit [PosSMulMono ℝ X] in
theorem contains_range (T : E →L[ℝ] X) (D : Submodule ℝ X) (hc : IsClosed (D : Set X))
    (hf : ∀ t, ∀ x ∈ family T t, x ∈ D) (x : E) : T x ∈ D := by
  have hblock (γ : Branch) (v : Block) : T (J γ v) ∈ D := by
    have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) v).map
      (T.comp (J γ)) (T.comp (J γ)).continuous
    refine hc.mem_of_tendsto h (Eventually.of_forall ?_)
    intro s
    exact D.sum_mem fun i _ => contains_axes T D hc hf γ i (v i)
  have he : Submodule.span ℝ {y : E | ∃ γ v, J γ v = y} ≤ D.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨γ,v,rfl⟩
    exact hblock γ v
  exact closure_minimal (show (_ : Set E) ⊆ T ⁻¹' (D : Set X) from he)
    (hc.preimage T.continuous) (J_dense x)

end Tree
end BL.F1
