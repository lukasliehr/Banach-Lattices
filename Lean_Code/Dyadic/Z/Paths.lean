import Lean_Code.Dyadic.Z.Paths.Moment

/-!
# Monotonicity of level energies and a uniform bound along dyadic paths

For each parent the gain is the sum of child energies minus its own
energy. It is nonnegative by convexity. A second use of convexity
bounds the energy of a parent by a combination of the gain and the
difference between that parent and a specified child. Both terms
telescope when summed along a path.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q6
open BL.Q8

namespace Paths

def gain (p : ℝ) (x : IntegrableSpace) {n : ℕ} (i : Node n) :=
  localMass p ⟨n+1,leftChild i⟩ x ^ 2 + localMass p ⟨n+1,rightChild i⟩ x ^ 2 -
    localMass p ⟨n,i⟩ x ^ 2

theorem gain_sum (p : ℝ) (x : IntegrableSpace) (n : ℕ) :
    levelEnergy p x (n+1) - levelEnergy p x n = ∑ i : Node n, gain p x i := by
  rw [levelEnergy,levelEnergy,sum_children n,← Finset.sum_sub_distrib]
  rfl

theorem mass_le (p : ℝ) (x : IntegrableSpace) (c : Cell) :
    localMass p c x ^ 2 ≤ levelEnergy p x c.1 :=
  Finset.single_le_sum (f := fun i : Node c.1 => localMass p ⟨c.1,i⟩ x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ c.2)

theorem nonneg (p : ℝ) (x : IntegrableSpace) (n : ℕ) : 0 ≤ levelEnergy p x n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {p : ℝ} (hp : 5/4 ≤ p) (hu : p ≤ 3/2) {x : IntegrableSpace} (hx : HasPower p x)
include hp hu hx

theorem gain_nn {n : ℕ} (i : Node n) : 0 ≤ gain p x i := by
  have hp' : 0 < p := by linarith
  have hr : 1 ≤ 2/p := (le_div_iff₀ hp').mpr (by linarith)
  have he := equal hr (moment_nn p x ⟨n+1,leftChild i⟩)
    (moment_nn p x ⟨n+1,rightChild i⟩)
  apply sub_nonneg.mpr
  simp only [mass_sq,moment_children hp'.le hx i,mesh_succ]
  linarith only [mul_le_mul_of_nonneg_left he (mesh_pos n).le]

theorem branch_bound (t : I) (n : ℕ) :
    localMass p (branch t n) x ^ 2 ≤
      11 * (localMass p (branch t n) x ^ 2 - localMass p (branch t (n+1)) x ^ 2) +
      20 * (levelEnergy p x (n+1) - levelEnergy p x n) := by
  let i := address n t
  have hgain : gain p x i ≤ levelEnergy p x (n+1) - levelEnergy p x n := by
    rw [gain_sum]
    exact Finset.single_le_sum (f := fun i : Node n => gain p x i)
      (fun _ _ => gain_nn hp hu hx _) (Finset.mem_univ i)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hgain (by norm_num : (0:ℝ) ≤ 20)) _)
  have hp' : 0 < p := by linarith
  have hr : 4/3 ≤ 2/p := (le_div_iff₀ hp').mpr (by linarith)
  have hr' : 2/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
  have hl := moment_nn p x ⟨n+1,leftChild i⟩
  have hh := moment_nn p x ⟨n+1,rightChild i⟩
  change localMass p ⟨n,i⟩ x ^ 2 ≤
    11 * (localMass p ⟨n,i⟩ x ^ 2 - localMass p (branch t (n+1)) x ^ 2) + 20 * gain p x i
  rcases branch_child t n with h | h
  · rw [h]
    simp only [gain,mass_sq,moment_children hp'.le hx i,mesh_succ]
    linarith only [mul_le_mul_of_nonneg_left (weighted hr hr' hl hh) (mesh_pos n).le]
  · rw [h]
    simp only [gain,mass_sq,moment_children hp'.le hx i,mesh_succ]
    have he := weighted hr hr' hh hl
    rw [add_comm] at he
    linarith only [mul_le_mul_of_nonneg_left he (mesh_pos n).le]

end Paths

open Paths

theorem levelEnergy_mono {p : ℝ} (hp : 5/4 ≤ p) (hu : p ≤ 3/2) {x : IntegrableSpace}
    (hx : HasPower p x) : Monotone (levelEnergy p x) := by
  refine monotone_nat_of_le_succ (fun n => sub_nonneg.mp ?_)
  rw [gain_sum]
  exact Finset.sum_nonneg (fun _ _ => gain_nn hp hu hx _)

theorem localMass_chain_twenty {p : ℝ} (hp : 5/4 ≤ p) (hu : p ≤ 3/2) {x : IntegrableSpace}
    (hx : HasPower p x) (t : I) (m : ℕ) :
    ∑ n ∈ Finset.range m, localMass p (branch t n) x ^ 2 ≤ 20 * levelEnergy p x m := by
  have h := Finset.sum_le_sum (s := Finset.range m) (fun n _ => branch_bound hp hu hx t n)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_range_sub' (fun n => localMass p (branch t n) x ^ 2),
    Finset.sum_range_sub (levelEnergy p x)] at h
  have he : localMass p (branch t 0) x ^ 2 ≤ levelEnergy p x 0 := mass_le p x _
  linarith only [h,he,nonneg p x 0,sq_nonneg (localMass p (branch t m) x)]

theorem localMass_chain {p : ℝ} (hp : 5/4 ≤ p) (hu : p ≤ 3/2) {x : IntegrableSpace}
    (hx : HasPower p x) (t : I) (m : ℕ) :
    ∑ n ∈ Finset.range m, localMass p (branch t n) x ^ 2 ≤ 100 * levelEnergy p x m :=
  (localMass_chain_twenty hp hu hx t m).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (nonneg p x m))

end BL.Q6
