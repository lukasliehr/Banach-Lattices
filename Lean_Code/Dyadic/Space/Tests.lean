import Lean_Code.Dyadic.Transfer.Defs
import Lean_Code.Free.Sufficient.Integral

/-! # Positive local tests and the function space norm on the unit interval -/

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace BL.Q8

abbrev μI : Measure unitInterval := volume
abbrev IntegrableSpace := Lp ℝ 1 μI
abbrev SquareSpace := Lp ℝ 2 μI

def root : Cell := ⟨0,0⟩

/-- At each cell one takes the supremum of positive linear tests applied to
the modulus. The top cell reads the L¹ norm. -/
structure Spec where
  check : Cell → Set (StrongDual ℝ IntegrableSpace)
  zero : ∀ i, 0 ∈ check i
  mono : ∀ i f, f ∈ check i → Monotone f
  first : BL.F8.integral μI ∈ check root

namespace Spec
variable (P : Spec)

abbrev Pick := (i : Cell) → ↥(P.check i)

instance : Nonempty P.Pick := ⟨fun i => ⟨0,P.zero i⟩⟩

def row (x : IntegrableSpace) (f : P.Pick) (i : Cell) := (f i).val |x|

theorem row_nn (x : IntegrableSpace) (f : P.Pick) (i : Cell) :
    0 ≤ P.row x f i := (map_zero (f i).val).symm.le.trans
  (P.mono i _ (f i).property (abs_nonneg x))

theorem row_mono {x y : IntegrableSpace} (h : |x| ≤ |y|) (f : P.Pick) (i : Cell) :
    P.row x f i ≤ P.row y f i := P.mono i _ (f i).property h

theorem row_add (x y : IntegrableSpace) (f : P.Pick) (i : Cell) :
    P.row (x+y) f i ≤ P.row x f i + P.row y f i :=
  (P.mono i _ (f i).property (abs_add_le x y)).trans_eq (map_add _ _ _)

theorem row_smul (t : ℝ) (x : IntegrableSpace) (f : P.Pick) :
    P.row (t • x) f = |t| • P.row x f := by
  have he : |t • x| = |t| • |x| := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_abs (t • x), Lp.coeFn_smul t x,
      Lp.coeFn_smul |t| |x|, Lp.coeFn_abs x] with z h1 h2 h3 h4
    rw [h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,smul_eq_mul,smul_eq_mul,abs_mul]
  funext i
  rw [row,he,map_smul]
  rfl

def Bounded (x : IntegrableSpace) (M : ℝ) : Prop :=
  ∀ s : Finset Cell, ∀ f : P.Pick, test s (P.row x f) ≤ M

theorem test_row_mono {x y : IntegrableSpace} (h : |x| ≤ |y|) (s : Finset Cell) (f : P.Pick) :
    test s (P.row x f) ≤ test s (P.row y f) :=
  test_mono Subset.rfl (fun i _ => by
    rw [abs_of_nonneg (P.row_nn _ _ _), abs_of_nonneg (P.row_nn _ _ _)]
    exact P.row_mono h f i)

theorem test_row_add (x y : IntegrableSpace) (s : Finset Cell) (f : P.Pick) :
    test s (P.row (x+y) f) ≤ test s (P.row x f) + test s (P.row y f) := by
  refine le_trans (test_mono Subset.rfl ?_) (test_add s _ _)
  intro i _
  rw [abs_of_nonneg (P.row_nn _ _ _)]
  exact (P.row_add x y f i).trans (le_abs_self _)

theorem check_le {x : IntegrableSpace} {M : ℝ} (hb : P.Bounded x M)
    (i : Cell) (f : StrongDual ℝ IntegrableSpace) (hf : f ∈ P.check i) : f |x| ≤ 2*M := by
  let g : P.Pick := Function.update (fun j => ⟨0,P.zero j⟩) i ⟨f,hf⟩
  have h := hb {i} g
  have hn := test_nonneg {i} (P.row x g)
  have he : P.row x g i = f |x| := by simp [row, g]
  have hs := pow_le_pow_left₀ hn h 2
  rw [test_sq, W, sum_singleton, gauge_smul, abs_of_nonneg (sq_nonneg _), he] at hs
  have hh := mul_le_mul_of_nonneg_left (weight_lower i) (sq_nonneg (f |x|))
  nlinarith [hn.trans h]

theorem l1_le {x : IntegrableSpace} {M : ℝ} (h : P.Bounded x M) : ‖x‖ ≤ 2*M := by
  simpa only [BL.F8.integral_abs] using P.check_le h root _ P.first


theorem Bounded.mono {P : Spec} {x y : IntegrableSpace} {M : ℝ} (h : P.Bounded y M)
    (he : |x| ≤ |y|) : P.Bounded x M :=
  fun s f => (P.test_row_mono he s f).trans (h s f)

theorem Bounded.add {P : Spec} {x y : IntegrableSpace} {M N : ℝ}
    (h : P.Bounded x M) (g : P.Bounded y N) : P.Bounded (x+y) (M+N) :=
  fun s f => (P.test_row_add x y s f).trans (add_le_add (h s f) (g s f))

theorem Bounded.smul {P : Spec} {x : IntegrableSpace} {M : ℝ}
    (h : P.Bounded x M) (t : ℝ) : P.Bounded (t • x) (|t| * M) := by
  intro s f
  rw [row_smul, test_smul, abs_abs]
  exact mul_le_mul_of_nonneg_left (h s f) (abs_nonneg _)

theorem zero_bound : P.Bounded 0 0 := by
  intro s f
  rw [show P.row 0 f = 0 by ext; simp [row], test_zero]

def finite : Submodule ℝ IntegrableSpace where
  carrier := {x | ∃ M, P.Bounded x M}
  zero_mem' := ⟨0,P.zero_bound⟩
  add_mem' := by
    rintro x y ⟨M,hM⟩ ⟨N,hN⟩
    exact ⟨_, hM.add hN⟩
  smul_mem' := by
    rintro a x ⟨M,hM⟩
    exact ⟨_,hM.smul a⟩

theorem mem_mono {x y : IntegrableSpace} (hy : y ∈ P.finite) (he : |x| ≤ |y|) :
    x ∈ P.finite := by
  obtain ⟨M,h⟩ := hy
  exact ⟨M,h.mono he⟩

theorem mem_abs {x : IntegrableSpace} (hx : x ∈ P.finite) : |x| ∈ P.finite :=
  P.mem_mono hx (abs_abs _).le

end Spec
end BL.Q8
