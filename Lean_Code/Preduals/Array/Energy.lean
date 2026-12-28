import Lean_Code.Preduals.Coordinate.Defs
import Lean_Code.Free.Upgrade.Majorant

/-!
# The finite test norms for the lattice predual obstruction

We use exponents 4 inside each monochromatic block and 8 across blocks.
This leaves the strict inequalities 2 < 4 < 8 needed by the two growth
comparisons and makes the eighth power polynomial.
-/

open Finset
open scoped Classical
noncomputable section

namespace BL.A3
variable {D : Coordinate} {K : Type}

abbrev Coloring (D : Coordinate) (K : Type) := K → K → Option D.H

def Clique (c : Coloring D K) (h : Option D.H) (s : Finset K) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i j = h

/-- An empty collection and empty blocks are permitted. They cost zero. -/
structure Test (c : Coloring D K) where
  J : Type
  [finite : Fintype J]
  group : J → Finset K
  label : J → D.H
  disj : Pairwise fun i j => Disjoint (group i) (group j)
  clique : ∀ i, Clique c (some (label i)) (group i)

attribute [instance] Test.finite

namespace Test
variable {c : Coloring D K}

def one (c : Coloring D K) (h : D.H) (s : Finset K) (hs : Clique c (some h) s) :
    Test c where
  J := Unit
  group _ := s
  label _ := h
  disj _ _ h := (h (Subsingleton.elim _ _)).elim
  clique _ := hs

def atoms (c : Coloring D K) (s : Finset K) : Test c where
  J := ↥s
  group i := {i.val}
  label _ := D.unit
  disj i j h := by simpa using (show i.val ≠ j.val from fun he => h (Subtype.ext he))
  clique i := by
    intro x hx y hy h
    exact (h ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

instance : Nonempty (Test c) := ⟨atoms c ∅⟩

variable (q : Test c) (x y : K → D.E)

def mass (j : q.J) : ℝ := ∑ i ∈ q.group j, D.p (q.label j) (x i) ^ 4

def energy : ℝ := ∑ j : q.J, q.mass x j ^ 2

def size : ℝ := q.energy x ^ (1 / (8:ℝ))

theorem mass_nn (j : q.J) : 0 ≤ q.mass x j := sum_nonneg fun _ _ => by positivity
theorem energy_nn : 0 ≤ q.energy x := sum_nonneg fun _ _ => by positivity
theorem size_nn : 0 ≤ q.size x := Real.rpow_nonneg (q.energy_nn x) _

theorem size_pow : q.size x ^ 8 = q.energy x := by
  unfold size
  rw [← Real.rpow_natCast, one_div, show ((8:ℕ) : ℝ) = 8 by norm_num,
    Real.rpow_inv_rpow (q.energy_nn _) (by norm_num)]

theorem energy_mono (h : ∀ i, |x i| ≤ |y i|) : q.energy x ≤ q.energy y := by
  apply sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (q.mass_nn x j)
  exact sum_le_sum fun i _ =>
    pow_le_pow_left₀ (D.p_nonneg _ _) (D.eval_mono _ (h i)) _

theorem size_mono (h : ∀ i, |x i| ≤ |y i|) : q.size x ≤ q.size y :=
  Real.rpow_le_rpow (q.energy_nn x) (q.energy_mono x y h) (by norm_num)

@[simp] theorem size_zero : q.size 0 = 0 := by
  simp [size, energy, mass, Coordinate.p]

theorem size_smul_le (a : ℝ) : q.size (a • x) ≤ |a| * q.size x := by
  have hm (j : q.J) : q.mass (a • x) j ≤ |a|^4 * q.mass x j := by
    rw [mass, mass, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (D.p_nonneg _ _)
    exact (D.eval_mono _ (BL.F1.Upgrade.abs_smul_le a (x i))).trans_eq
      (by rw [map_smul]; rfl)
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (mul_nonneg (abs_nonneg _) (q.size_nn _))
  rw [mul_pow, size_pow, size_pow, energy, energy, mul_sum]
  refine sum_le_sum fun j _ => (pow_le_pow_left₀ (q.mass_nn _ _) (hm j) 2).trans_eq ?_
  ring


private theorem finite_triangle {ι : Type} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i) (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ s, c i ^ k) ^ (1 / (k:ℝ)) ≤
      (∑ i ∈ s, a i ^ k) ^ (1 / (k:ℝ)) + (∑ i ∈ s, b i ^ k) ^ (1 / (k:ℝ)) := by
  have H := Real.Lp_add_le s a b (by exact_mod_cast hk : (1:ℝ) ≤ k)
  simp only [Real.rpow_natCast, abs_of_nonneg (ha _), abs_of_nonneg (hb _),
    abs_of_nonneg (add_nonneg (ha _) (hb _))] at H
  refine le_trans (Real.rpow_le_rpow ?_ (sum_le_sum
    (fun i _ => pow_le_pow_left₀ (hc i) (h i) k)) (by positivity)) H
  exact sum_nonneg fun i _ => pow_nonneg (hc i) _

def localNorm (j : q.J) : ℝ := q.mass x j ^ (1/(4:ℝ))

theorem local_nonneg (j : q.J) : 0 ≤ q.localNorm x j :=
  Real.rpow_nonneg (q.mass_nn x j) _

theorem local_add (j : q.J) : q.localNorm (x+y) j ≤ q.localNorm x j + q.localNorm y j := by
  have hadd (i : K) : D.p (q.label j) ((x+y) i) ≤
      D.p (q.label j) (x i) + D.p (q.label j) (y i) :=
    (D.eval_mono _ (abs_add_le _ _)).trans_eq (map_add _ _ _)
  simpa only [localNorm, mass, Nat.cast_ofNat] using finite_triangle (q.group j)
    _ _ _ (fun i => D.p_nonneg _ (x i)) (fun i => D.p_nonneg _ (y i))
    (fun i => D.p_nonneg _ ((x+y) i)) hadd 4 (by decide)

theorem local_power (j : q.J) : q.localNorm x j ^ 8 = q.mass x j ^ 2 := by
  have h : q.localNorm x j ^ 4 = q.mass x j := by
    rw [localNorm, one_div, ← Real.rpow_natCast, Nat.cast_ofNat,
      Real.rpow_inv_rpow (q.mass_nn _ _) (by norm_num)]
  rw [show (8:ℕ) = 4*2 from rfl, pow_mul, h]

theorem size_add : q.size (x+y) ≤ q.size x + q.size y := by
  simpa only [size, energy, Nat.cast_ofNat, local_power] using finite_triangle univ _ _ _
    (q.local_nonneg x) (q.local_nonneg y) (q.local_nonneg (x+y)) (q.local_add x y) 8 (by decide)

theorem atoms_energy (s : Finset K) :
    (atoms c s).energy x = ∑ i ∈ s, ‖x i‖ ^ 8 := by
  simp only [energy, mass, atoms, sum_singleton, D.p_unit, ← pow_mul]
  exact sum_attach s (fun i => ‖x i‖ ^ 8)

theorem atoms_size (i : K) : (atoms c {i}).size x = ‖x i‖ := by
  apply (pow_left_inj₀ (size_nn _ _) (norm_nonneg _) (by decide : (8:ℕ) ≠ 0)).mp
  rw [size_pow]
  rw [atoms_energy, sum_singleton]

end Test
end BL.A3
