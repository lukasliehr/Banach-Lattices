import Lean_Code.Dyadic.Mass.Integrals

/-!
# Dyadic energy and estimates on a path

The energy increase at a parent is half the square of the difference
of the two child masses. A scalar inequality accounts for the mass on
one path by this increase and a telescoping difference.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q8

private def childMap (n : ℕ) (p : Node n × Bool) : Node (n+1) :=
  if p.2 then leftChild p.1 else rightChild p.1

private theorem child_bijective (n : ℕ) : Function.Bijective (childMap n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have he := congrArg Fin.val h
    cases b <;> cases c <;> simp [childMap, leftChild, rightChild] at he ⊢
    all_goals first | (apply Fin.ext; omega) | omega
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, pow_succ]

theorem sum_children (n : ℕ) (f : Node (n+1) → ℝ) :
    ∑ j, f j = ∑ i : Node n, (f (leftChild i) + f (rightChild i)) := by
  have he := Equiv.sum_comp (Equiv.ofBijective _ (child_bijective n)) f
  rw [← he, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem mass_children (x : RealLp 1) {n : ℕ} (i : Node n) :
    2 * mass ⟨n,i⟩ x ^ 2 =
      (mass ⟨n+1,leftChild i⟩ x + mass ⟨n+1,rightChild i⟩ x) ^ 2 := by
  simp only [mass, cut_norm_eq_integral]
  rw [integral_children i (L1.integrable_coeFn x).norm, ← add_div, div_pow, div_pow,
    Real.sq_sqrt (mesh_pos n).le, Real.sq_sqrt (mesh_pos (n+1)).le, mesh_succ]
  ring

def energyGain (x : RealLp 1) {n : ℕ} (i : Node n) : ℝ :=
  mass ⟨n+1,leftChild i⟩ x ^ 2 + mass ⟨n+1,rightChild i⟩ x ^ 2 - mass ⟨n,i⟩ x ^ 2

theorem energyGain_nonneg (x : RealLp 1) {n : ℕ} (i : Node n) : 0 ≤ energyGain x i := by
  unfold energyGain
  nlinarith only [mass_children x i,
    sq_nonneg (mass ⟨n+1,leftChild i⟩ x - mass ⟨n+1,rightChild i⟩ x)]

theorem energy_sub_eq (x : RealLp 1) (n : ℕ) :
    energy x (n+1) - energy x n = ∑ i : Node n, energyGain x i := by
  rw [energy, energy, sum_children n, ← Finset.sum_sub_distrib]
  rfl

theorem energy_mono (x : RealLp 1) : Monotone (energy x) := by
  refine monotone_nat_of_le_succ (fun n => sub_nonneg.mp ?_)
  rw [energy_sub_eq]
  exact Finset.sum_nonneg (fun _ _ => energyGain_nonneg x _)

theorem mass_le_energy (x : RealLp 1) (c : Cell) :
    mass c x ^ 2 ≤ energy x c.1 :=
  Finset.single_le_sum (f := fun i : Node c.1 => mass ⟨c.1,i⟩ x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ c.2)

theorem mass_root (x : RealLp 1) (i : Node 0) : mass ⟨0,i⟩ x = ‖x‖ := by
  rw [mass, cut_norm_eq_integral, region_root, setIntegral_univ, ← L1.norm_eq_integral_norm]
  simp [mesh]

theorem energy_zero (x : RealLp 1) : energy x 0 = ‖x‖ ^ 2 := by
  simp [energy, mass_root, Node]

theorem norm_sq_le_energy (x : RealLp 1) (n : ℕ) : ‖x‖ ^ 2 ≤ energy x n :=
  (energy_zero x).symm.trans_le (energy_mono x (Nat.zero_le n))

theorem branch_child (t : I) (n : ℕ) :
    branch t (n+1) = ⟨n+1,leftChild (address n t)⟩ ∨
    branch t (n+1) = ⟨n+1,rightChild (address n t)⟩ := by
  have h := mem_address n t
  rw [region_children] at h
  exact h.imp branch_eq branch_eq

private theorem scalar_step {a y z : ℝ} (he : 2 * a ^ 2 = (y+z)^2) :
    a ^ 2 ≤ 4 * (a ^ 2 - y ^ 2) + 12 * (y ^ 2 + z ^ 2 - a ^ 2) := by
  nlinarith only [he, sq_nonneg (y-z), sq_nonneg (y - 3*z)]

private theorem mass_path_step (x : RealLp 1) (t : I) (n : ℕ) :
    mass (branch t n) x ^ 2 ≤
      4 * (mass (branch t n) x ^ 2 - mass (branch t (n+1)) x ^ 2) +
      12 * (energy x (n+1) - energy x n) := by
  have hu : energyGain x (address n t) ≤ energy x (n+1) - energy x n := by
    rw [energy_sub_eq]
    exact Finset.single_le_sum (f := fun i : Node n => energyGain x i)
      (fun _ _ => energyGain_nonneg x _) (Finset.mem_univ _)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 12)) _)
  have he := mass_children x (address n t)
  unfold energyGain
  rcases branch_child t n with h | h
  · rw [h]
    exact scalar_step he
  · rw [h, add_comm (mass ⟨n+1,leftChild (address n t)⟩ x ^ 2)]
    rw [add_comm (mass ⟨n+1,leftChild (address n t)⟩ x)] at he
    exact scalar_step he

theorem mass_chain (x : RealLp 1) (t : I) (m : ℕ) :
    ∑ n ∈ Finset.range m, mass (branch t n) x ^ 2 ≤ 12 * energy x m := by
  have h := Finset.sum_le_sum (s := Finset.range m) (fun n _ => mass_path_step x t n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun n => mass (branch t n) x ^ 2),
    Finset.sum_range_sub (energy x)] at h
  have he : mass (branch t 0) x ^ 2 ≤ energy x 0 := mass_le_energy x _
  linarith only [h,he,energy_nonneg x 0,sq_nonneg (mass (branch t m) x)]

end BL.Q8
