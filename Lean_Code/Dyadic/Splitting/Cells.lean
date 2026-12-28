import Lean_Code.Dyadic.Space.Square
import Lean_Code.Dyadic.Partition.Local
import Lean_Code.Dyadic.Stages
import Lean_Code.Dyadic.Splitting.Averages

/-! # Finite disjoint expansions on dyadic levels -/

open Filter Topology MeasureTheory Finset
open scoped BL
noncomputable section
namespace BL.Q6.Splitting
open Q8 Q8.Spec Q8.Spec.Space

variable {P : Spec} (h : P.SquareBound)

def cell (n : ℕ) (i : Node n) : P.Space := embed h (cellIndicator 2 ⟨n,i⟩)

def sample (P : Spec) (n : ℕ) (i : Node n) : P.Space →L[ℝ] ℝ :=
  (cellAverageCLM ⟨n,i⟩).comp (toL1 P)

theorem cell_val (n : ℕ) (i : Node n) : (cell h n i).val = cellIndicator 1 ⟨n,i⟩ :=
  toOne_cellIndicator 2 _

theorem cell_disjoint (n : ℕ) :
    Pairwise fun i j => DisjointVec (cell h n i) (cell h n j) := by
  intro i j hne
  apply Space.ext
  rw [val_inf, val_abs, val_abs, cell_val,cell_val,val_zero]
  let x := cellIndicator 1 ⟨n,i⟩
  let y := cellIndicator 1 ⟨n,j⟩
  change |x| ⊓ |y| = 0
  apply Lp.ext
  filter_upwards [Lp.coeFn_inf |x| |y|, Lp.coeFn_abs x, Lp.coeFn_abs y,
    cellIndicator_ae 1 ⟨n,i⟩, cellIndicator_ae 1 ⟨n,j⟩, Lp.coeFn_zero ℝ 1 μI]
    with t ht hx hy hxi hyj hz
  change x t = _ at hxi
  change y t = _ at hyj
  rw [ht,Pi.inf_apply,hx,hy,hxi,hyj,hz]
  by_cases hi : t ∈ region ⟨n,i⟩
  · have hj : t ∉ region ⟨n,j⟩ := Set.disjoint_left.mp (region_disjoint n hne) hi
    simp [hi,hj]
  · rw [Set.indicator_of_notMem hi, abs_zero, inf_eq_left.mpr (abs_nonneg _)]
    rfl

theorem recover (n : ℕ) {x : P.Space} (hx : dyadic n x.val = x.val) :
    x = ∑ i, sample P n i x • cell h n i := by
  apply Space.ext
  simp only [val_sum, val_smul, cell_val]
  exact hx.symm.trans (dyadicLp_sum 1 n x.val)

theorem stop_strict : StrictMono Stage.stop :=
  fun _ _ h => (Stage.ordered h).trans_lt (Stage.first_lt_stop _)

variable (E : ℕ → P.Space →L[ℝ] P.Space)
    (hE : ∀ n x, (E n x).val = dyadic (Stage.stop n) x.val)
include hE

theorem tower (i j : ℕ) (x : P.Space) : E i (E j x) = E (min i j) x := by
  apply Space.ext
  rw [hE,hE,hE,dyadic_tower,stop_strict.monotone.map_min]

include h in
theorem dense_fixed (hr : P.Regular) :
    Dense {x : P.Space | ∃ m : ℕ, ∀ n ≥ m, E n x = x} := by
  intro x
  refine closure_minimal ?_ isClosed_closure (embed_dense h hr x)
  rintro _ ⟨z,rfl⟩
  apply mem_closure_of_tendsto ((embed h).continuous.tendsto z |>.comp (tendsto_dyadic_two z))
  refine Eventually.of_forall (fun n => ⟨n,fun m hm => ?_⟩)
  change E m (embed h (dyadicLp 2 n z)) = embed h (dyadicLp 2 n z)
  apply Space.ext
  rw [hE,embed_val,toOne_dyadic,dyadic_tower,min_eq_right (hm.trans (stop_strict.id_le m))]

end BL.Q6.Splitting
end
