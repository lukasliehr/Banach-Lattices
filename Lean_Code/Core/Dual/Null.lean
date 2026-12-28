import Lean_Code.Core.Dual.Complete
import Lean_Code.Core.Band.Projection

/-! # Weak-star limits of increasing families and null bands of evaluations -/

open Filter Topology Set
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [PosSMulMono ℝ X] in
theorem dual_weakStar_tendsto_of_lub {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {f : ι → StrongDual ℝ X} {z : StrongDual ℝ X} (hm : Monotone f)
    (hz : IsLUB (Set.range f) z) :
    Tendsto (fun i => (f i).toWeakDual) atTop (𝓝 z.toWeakDual) := by
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  exact dual_tendsto_of_lub hm hz

/-- All functionals whose modulus vanishes at a fixed positive vector. -/
def dualNull (x : X) (hx : 0 ≤ x) : Submodule ℝ (StrongDual ℝ X) where
  carrier := {f | |f| x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    have hu := abs_add_le f g x hx
    rw [add_apply, show |f| x = 0 from hf, show |g| x = 0 from hg, zero_add] at hu
    exact le_antisymm hu (dual_nonneg_iff.mp (abs_nonneg _) x hx)
  smul_mem' := by
    intro r f hf
    have hu := F1.Upgrade.abs_smul_le r f x hx
    rw [smul_apply, show |f| x = 0 from hf, smul_zero] at hu
    exact le_antisymm hu (dual_nonneg_iff.mp (abs_nonneg _) x hx)

theorem mem_dualNull {x : X} {hx : 0 ≤ x} {f : StrongDual ℝ X} :
    f ∈ dualNull x hx ↔ |f| x = 0 := Iff.rfl

theorem mem_dualNull_of_pos {x : X} {hx : 0 ≤ x} {f : StrongDual ℝ X} (hf : 0 ≤ f) :
    f ∈ dualNull x hx ↔ f x = 0 := by
  rw [mem_dualNull, abs_of_nonneg hf]

theorem dualNull_band {x : X} (hx : 0 ≤ x) : IsBand (dualNull x hx) := by
  have hideal : IsLatticeIdeal (dualNull x hx) := by
    intro f g hg h
    exact mem_dualNull.mpr (le_antisymm ((h x hx).trans_eq (mem_dualNull.mp hg))
      (dual_nonneg_iff.mp (abs_nonneg _) x hx))
  refine ⟨hideal, ?_⟩
  intro s hn hs hpos z hz
  let d := {f : StrongDual ℝ X | f ∈ dualNull x hx ∧ 0 ≤ f ∧ f ≤ z}
  have hsd : s ⊆ d := fun _ h => ⟨hs h, hpos _ h, hz.1 h⟩
  have hdir : DirectedOn (· ≤ ·) d := by
    intro f hf g hg
    exact ⟨f ⊔ g, ⟨hideal.sup_mem hf.1 hg.1, hf.2.1.trans le_sup_left,
      sup_le hf.2.2 hg.2.2⟩, le_sup_left, le_sup_right⟩
  have hlub : IsLUB d z := ⟨fun _ h => h.2.2, fun _ hu => hz.2 fun _ h => hu (hsd h)⟩
  obtain ⟨f, hf⟩ := hn
  have hp := (hpos f hf).trans (hz.1 hf)
  apply (mem_dualNull_of_pos hp).mpr
  refine le_antisymm ?_ (dual_nonneg_iff.mp hp x hx)
  apply (dual_lub_apply ⟨f, hsd hf⟩ hdir hlub hx).2
  rintro _ ⟨g, hg, rfl⟩
  exact ((mem_dualNull_of_pos hg.2.1).mp hg.1).le

end BL
