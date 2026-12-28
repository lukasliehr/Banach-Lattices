import Lean_Code.Preduals.Array.Energy

/-! # The real Banach lattice of colored arrays -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace BL.A3
variable {D : Coordinate} {K : Type} (c : Coloring D K)

def finiteTests : Submodule ℝ (K → D.E) where
  carrier := {x | ∃ M : ℝ, ∀ q : Test c, q.size x ≤ M}
  zero_mem' := ⟨0, fun q => q.size_zero.le⟩
  add_mem' := by
    rintro x y ⟨M,hM⟩ ⟨N,hN⟩
    exact ⟨M+N, fun q => (q.size_add x y).trans (add_le_add (hM q) (hN q))⟩
  smul_mem' := by
    rintro a x ⟨M,hM⟩
    exact ⟨|a| * M, fun q => (q.size_smul_le x a).trans (mul_le_mul_of_nonneg_left (hM q)
      (abs_nonneg _))⟩

def Arrays := ↥(finiteTests c)

namespace Arrays
variable {c}

instance : AddCommGroup (Arrays c) := inferInstanceAs (AddCommGroup ↥(finiteTests c))
instance : Module ℝ (Arrays c) := inferInstanceAs (Module ℝ ↥(finiteTests c))

def val (x : Arrays c) : K → D.E := (show ↥(finiteTests c) from x).val

theorem member (x : Arrays c) : x.val ∈ finiteTests c :=
  (show ↥(finiteTests c) from x).property

@[ext] theorem ext {x y : Arrays c} (he : ∀ i, x.val i = y.val i) : x = y :=
  Subtype.ext (funext he)

def read (c : Coloring D K) : Arrays c →ₗ[ℝ] (K → D.E) :=
  (finiteTests c).subtype

@[simp] theorem val_zero : (0 : Arrays c).val = 0 := rfl
@[simp] theorem val_add (x y : Arrays c) : (x+y).val = x.val+y.val := rfl
@[simp] theorem val_sub (x y : Arrays c) : (x-y).val = x.val-y.val := rfl
@[simp] theorem val_neg (x : Arrays c) : (-x).val = -x.val := rfl
@[simp] theorem val_smul (t : ℝ) (x : Arrays c) : (t • x).val = t • x.val := rfl
@[simp] theorem val_sum {I : Type*} (s : Finset I) (x : I → Arrays c) :
    (∑ i ∈ s, x i).val = ∑ i ∈ s, (x i).val := map_sum (read c) _ _

theorem mem_of_abs_le {y x : K → D.E} (hx : x ∈ finiteTests c)
    (hy : ∀ i, |y i| ≤ |x i|) : y ∈ finiteTests c := by
  obtain ⟨M,hM⟩ := hx
  exact ⟨M, fun q => (q.size_mono _ _ hy).trans (hM q)⟩

theorem mem_abs {x : K → D.E} (hx : x ∈ finiteTests c) : |x| ∈ finiteTests c :=
  mem_of_abs_le hx fun _ => (abs_abs _).le

instance : Lattice (Arrays c) := by
  refine Subtype.lattice (P := fun x => x ∈ finiteTests c) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact (finiteTests c).smul_mem _ ((finiteTests c).add_mem ((finiteTests c).add_mem hx hy)
      (mem_abs ((finiteTests c).sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact (finiteTests c).smul_mem _ ((finiteTests c).sub_mem ((finiteTests c).add_mem hx hy)
      (mem_abs ((finiteTests c).sub_mem hy hx)))

instance : IsOrderedAddMonoid (Arrays c) where
  add_le_add_left _ _ h _ i := add_le_add_left (h i) _
  add_le_add_right _ _ h _ i := add_le_add_right (h i) _

instance : PosSMulMono ℝ (Arrays c) where
  smul_le_smul_of_nonneg_left _ ha _ _ h i := smul_le_smul_of_nonneg_left (h i) ha

def gauge (x : Arrays c) := ⨆ q : Test c, q.size x.val

theorem le_gauge (x : Arrays c) (q : Test c) : q.size x.val ≤ gauge x := by
  obtain ⟨M,hM⟩ := x.member
  exact le_ciSup (show BddAbove (Set.range fun q : Test c => q.size x.val) from
    ⟨M, by rintro _ ⟨r,rfl⟩; exact hM r⟩) q

theorem gauge_mono {x y : Arrays c} (h : |x| ≤ |y|) : gauge x ≤ gauge y :=
  ciSup_le fun q => (q.size_mono _ _ (fun i => h i)).trans (le_gauge y q)

theorem gauge_smul_le (a : ℝ) (x : Arrays c) : gauge (a • x) ≤ |a| * gauge x :=
  ciSup_le fun q => (q.size_smul_le _ a).trans
    (mul_le_mul_of_nonneg_left (le_gauge _ q) (abs_nonneg a))

def arrayNorm : AddGroupNorm (Arrays c) where
  toFun := gauge
  map_zero' := by simp [gauge]
  add_le' x y := ciSup_le fun q => (q.size_add _ _).trans (add_le_add (le_gauge x q) (le_gauge y q))
  neg' x := le_antisymm (gauge_mono (abs_neg _).le) (gauge_mono (abs_neg _).ge)
  eq_zero_of_map_eq_zero' x hx := by
    change gauge x = 0 at hx
    apply Subtype.ext
    funext i
    exact norm_le_zero_iff.mp (((Test.atoms_size (c := c) x.val i).symm.le.trans
      (le_gauge x _)).trans_eq hx)

instance : NormedAddCommGroup (Arrays c) := arrayNorm.toNormedAddCommGroup
instance : NormedSpace ℝ (Arrays c) where
  norm_smul_le a x := by rw [Real.norm_eq_abs]; exact gauge_smul_le a x

instance : HasSolidNorm (Arrays c) := ⟨fun _ _ h => gauge_mono h⟩

theorem norm_le {x : Arrays c} {M : ℝ} (h : ∀ q : Test c, q.size x.val ≤ M) :
    ‖x‖ ≤ M := ciSup_le h

theorem energy_le (x : Arrays c) (q : Test c) : q.energy x.val ≤ ‖x‖^8 :=
  (q.size_pow _).symm.le.trans (pow_le_pow_left₀ (q.size_nn _) (le_gauge x q) 8)

theorem norm_le_of_energy {x : Arrays c} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ q : Test c, q.energy x.val ≤ M^8) : ‖x‖ ≤ M :=
  norm_le fun q => le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hm
    ((q.size_pow _).le.trans (h q))

theorem coord_le (x : Arrays c) (i : K) : ‖x.val i‖ ≤ ‖x‖ :=
  (Test.atoms_size (c := c) x.val i).symm.le.trans (le_gauge x _)

def proj (c : Coloring D K) (i : K) : Arrays c →L[ℝ] D.E :=
  LinearMap.mkContinuous ((LinearMap.proj i).comp (read c)) 1
    (fun x => by rw [one_mul]; exact coord_le x i)

@[simp] theorem proj_apply (x : Arrays c) (i : K) : proj c i x = x.val i := rfl
@[simp] theorem val_abs (x : Arrays c) : (|x|).val = |x.val| := rfl

theorem norm_le_iff (x : Arrays c) (r : ℝ) (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ q : Test c, q.energy x.val ≤ r ^ 8 := by
  exact ⟨fun h q => (energy_le x q).trans (pow_le_pow_left₀ (norm_nonneg _) h _),
    fun h => norm_le_of_energy hr h⟩

end Arrays
end BL.A3

