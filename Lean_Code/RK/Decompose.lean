import Lean_Code.RK.PSums

/-! # The matrix columns and the positive residual -/
open Filter Topology Set
noncomputable section
namespace BL.RK.System

open Y

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}

theorem summing_space (K : Mat Src Tgt) (hr : K.RootNull)
    (hs : ∀ (i : Rank) (r : Slot Src), r ∈ (S.req i).src →
      Tendsto (fun n => K.op (r.part (S.lab i) n)) atTop (𝓝 0)) :
    S.E.space ≤ K.summing := by
  intro x hx
  refine S.E.induction (P := fun x => x ∈ K.summing) K.summing_closed
    (fun _ hu => K.summing_U hr hu) ?_ (fun _ _ => K.summing.add_mem)
    (fun r _ => K.summing.smul_mem r) hx
  intro i
  change lift ((S.req i).src.v (S.lab i)) ∈ K.summing
  have hh (l : Batch Src) (hl : ∀ r ∈ l, r ∈ (S.req i).src) :
      lift (l.v (S.lab i)) ∈ K.summing := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [Batch.v_cons,map_add]
      exact K.summing.add_mem
        (K.summing_strip hr (r.strip _) (hs i r (hl _ (List.mem_cons_self ..))))
        (ih fun p h => hl p (List.mem_cons_of_mem _ h))
  exact hh _ fun _ h => h

theorem col_mem (h : S.E.Acts S.F T M) (c₀ c₁ : ℝ) (K : Mat Src Tgt)
    (he : ∀ x, M.op x = c₀ • proj 0 x + c₁ • proj 1 x + K.op x)
    (hr : K.RootNull) (p : Vertex Src) : K.op (atom p) ∈ S.F.space := by
  have ht : Tendsto (fun n => K.op (shell p n)) atTop (𝓝 (K.op (atom p))) := by
    simpa only [shell,map_add,add_zero] using
      (K.lift_null (Strip.initial p) (hr p)).const_add (K.op (atom p))
  refine S.F.closed.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let x := S.E.sh p n
  have hh : K.op x.val = (T x).val - (c₀ • proj 0 x.val + c₁ • proj 1 x.val) := by
    rw [← h.agree x (shell_U p n), he,add_sub_cancel_left]
  change K.op x.val ∈ S.F.space
  rw [hh]
  exact S.F.space.sub_mem (T x).property (S.F.space.add_mem
    (S.F.space.smul_mem _ (S.Proj 0 x).property)
    (S.F.space.smul_mem _ (S.Proj 1 x).property))

theorem map_into (K : Mat Src Tgt) (hcol : ∀ p, K.op (atom p) ∈ S.F.space)
    (hs : S.E.space ≤ K.summing) (x : S.E.X) : K.op x.val ∈ S.F.space := by
  have ht := K.summing_series (hs x.property)
  exact S.F.closed.mem_of_tendsto ht (Eventually.of_forall fun s =>
    S.F.space.sum_mem (fun p _ => S.F.space.smul_mem _ (hcol p)))

theorem lift_series (K : Mat Src Tgt) (hcol : ∀ p, K.op (atom p) ∈ S.F.space)
    (hs : S.E.space ≤ K.summing) (x : S.E.X) :
    HasSum (fun p => x.val p • (⟨K.op (atom p), hcol p⟩ : S.F.X))
      (⟨K.op x.val, map_into K hcol hs x⟩ : S.F.X) := by
  change Tendsto _ _ _
  rw [tendsto_subtype_rng]
  have hv (s : Finset (Vertex Src)) :
      (∑ p ∈ s, x.val p • (⟨K.op (atom p), hcol p⟩ : S.F.X)).val =
      ∑ p ∈ s, x.val p • K.op (atom p) := by
    change S.F.space.subtype _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul S.F.space.subtype _ _
  simp only [hv]
  exact K.summing_series (hs x.property)

theorem decompose (h : S.E.Acts S.F T M) (c₀ c₁ : ℝ) (K : Mat Src Tgt)
    (he : ∀ x, M.op x = c₀ • proj 0 x + c₁ • proj 1 x + K.op x)
    (hroot : ∀ p : Vertex Src, Tendsto
      (fun n => K.op (tail p n (shift (atom p)))) atTop (𝓝 0))
    (hslot : ∀ (i : Rank) (r : Slot Src), r ∈ (S.req i).src →
      Tendsto (fun n => K.op (r.part (S.lab i) n)) atTop (𝓝 0)) :
    ∃ (g : Vertex Src → S.F.X) (D : S.E.X →L[ℝ] S.F.X),
      (∀ p, 0 ≤ g p) ∧ (∀ x, 0 ≤ x → 0 ≤ D x) ∧
      (∀ x : S.E.X, x.val ∈ U Src → D x = 0) ∧
      ∀ x : S.E.X, 0 ≤ x → HasSum (fun p => x.val p • g p)
        (T x - c₀ • S.Proj 0 x - c₁ • S.Proj 1 x - D x) := by
  have hc := col_mem h c₀ c₁ K he hroot
  have hs := summing_space K hroot hslot
  let A : S.E.X →L[ℝ] S.F.X := (K.op.comp S.E.space.subtypeL).codRestrict
    S.F.space (map_into K hc hs)
  let D := T - c₀ • S.Proj 0 - c₁ • S.Proj 1 - A
  have hh (x : S.E.X) : (D x).val = (T x).val - M.op x.val := by
    change (T x).val - c₀ • proj 0 x.val - c₁ • proj 1 x.val - K.op x.val =
      (T x).val - M.op x.val
    rw [he]; abel
  refine ⟨fun p => ⟨K.op (atom p),hc p⟩,D,fun p => K.pos (atom_nonneg p),?_,?_,?_⟩
  · intro x hx
    change 0 ≤ (D x).val
    rw [hh]
    exact sub_nonneg.mpr (h.lower x hx)
  · intro x hx
    apply Subtype.ext
    rw [hh,h.agree x hx,sub_self]
    rfl
  · intro x _
    have hd : D x = T x - c₀ • S.Proj 0 x - c₁ • S.Proj 1 x - A x := rfl
    rw [hd,sub_sub_cancel]
    exact lift_series K hc hs x

end BL.RK.System
