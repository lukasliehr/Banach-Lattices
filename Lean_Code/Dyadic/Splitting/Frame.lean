import Lean_Code.Dyadic.Splitting.Cells
import Lean_Code.Dyadic.Splitting.Triple

/-! # The cell frame of the consecutive differences -/

open Finset
open scoped BL
noncomputable section
namespace BL.Q6.Splitting
open Q8 Q8.Spec Q8.Spec.Space

abbrev topLevel (s : ℕ → Finset ℕ) (j : ℕ) := Stage.stop (last s j)

abbrev Coord (s : ℕ → Finset ℕ) := Σ j : ℕ, Node (topLevel s j)

variable {P : Spec} (h : P.SquareBound) (E : ℕ → P.Space →L[ℝ] P.Space)
    (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)

def vec (p : Coord s) : P.Space :=
  triple (diff E c s) p.1 (cell h (topLevel s p.1) p.2)

def form (p : Coord s) : P.Space →L[ℝ] ℝ :=
  (sample P (topLevel s p.1) p.2).comp (diff E c s p.1)

def row (x : P.Space) (j : ℕ) (F : Finset (Node (topLevel s j))) : P.Space :=
  ∑ i ∈ F, sample P (topLevel s j) i (diff E c s j x) • cell h (topLevel s j) i

theorem sum_row (x : P.Space) (t : Finset ℕ)
    (F : ∀ j, Finset (Node (topLevel s j))) :
    ∑ p ∈ t.sigma F, form E c s p x • vec h E c s p =
      ∑ j ∈ t, triple (diff E c s) j (row h E c s x j (F j)) := by
  rw [sum_sigma]
  simp only [row,form,vec,map_sum,map_smul,ContinuousLinearMap.comp_apply]

variable (hE : ∀ n x, (E n x).val = dyadic (Stage.stop n) x.val)
    (d : Data E c s)
include hE d

theorem recover_diff (x : P.Space) (j n : ℕ) (hn : last s j ≤ n) :
    diff E c s j x =
      ∑ i, sample P (Stage.stop n) i (diff E c s j x) • cell h (Stage.stop n) i := by
  apply recover
  rw [← hE, d.fix_diff hn]

theorem row_full (x : P.Space) (j : ℕ) : row h E c s x j univ = diff E c s j x :=
  (recover_diff h E c s hE d x j _ le_rfl).symm

theorem row_le (x : P.Space) (j : ℕ) (F : Finset (Node (topLevel s j))) :
    |row h E c s x j F| ≤ |diff E c s j x| := by
  refine le_trans (b := |row h E c s x j univ|) ?_ (congrArg abs (row_full h E c s hE d x j)).le
  exact array_mask F _ (cell_disjoint h _) _

theorem expansion (x : P.Space) {m : ℕ} (hx : ∀ n ≥ m, E n x = x) :
    HasSum (fun p => form E c s p x • vec h E c s p) x := by
  have he : ∑ p ∈ (range (m+1)).sigma (fun j => (univ : Finset (Node (topLevel s j)))),
      form E c s p x • vec h E c s p = x := by
    rw [sum_row]
    simp only [row_full h E c s hE d, d.triple_fixes, telescope, d.avg_fixed hx m le_rfl]
  apply (congrArg (HasSum (fun p => form E c s p x • vec h E c s p)) he).mp
  apply hasSum_sum_of_ne_finset_zero
  intro p hp
  have hlt : m < p.1 := by
    simp only [mem_sigma,mem_range,mem_univ,and_true] at hp
    omega
  simp only [form,ContinuousLinearMap.comp_apply,d.diff_zero_of_fixed hx p.1 hlt,map_zero,zero_smul]

theorem frame_bound (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t : Finset ℕ, ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → ∀ x : P.Space,
      ‖∑ j ∈ t, e j • diff E c s j x‖ ≤ C * ‖x‖)
    (S : Finset (Coord s)) (x : P.Space) :
    ‖∑ p ∈ S, form E c s p x • vec h E c s p‖ ≤ 12 * C^2 * ‖x‖ := by
  classical
  let t := S.image Sigma.fst
  let F (j : ℕ) := (univ : Finset (Node (topLevel s j))).filter
    (fun i => (⟨j,i⟩ : Coord s) ∈ S)
  have he : S = t.sigma F := by
    ext p
    rw [mem_sigma,mem_filter]
    exact ⟨fun hp => ⟨mem_image_of_mem _ hp,mem_univ _,hp⟩,fun hp => hp.2.2⟩
  let n := t.sup (last s)
  let a := fun j i => sample P (Stage.stop n) i (diff E c s j x)
  rw [he,sum_row]
  refine masked_bound (diff E c s) C hbound hC t x (fun j => row h E c s x j (F j))
    (fun j _ => row_le h E c s hE d x j (F j))
    _ (cell_disjoint h (Stage.stop n)) a (fun j hj => ?_)
  exact recover_diff h E c s hE d x j n (le_sup (f := last s) hj)

end BL.Q6.Splitting
end
