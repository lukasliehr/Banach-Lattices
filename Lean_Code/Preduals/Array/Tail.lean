import Lean_Code.Preduals.Array.Estimates

/-!
# Bounded subsums and coordinate convergence

For coordinatewise null vectors, uniformly bounded finite subsums force norm
convergence to zero. A test close to the supremum of all subsum energies
leaves little room for a test on the complementary coordinates.
-/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace BL.A3
variable {D : Coordinate} {K : Type} {c : Coloring D K}

namespace Test
variable (q r : Test c)

/-- Append all groups of the second test, omitting the indices used by the first. -/
def append : Test c where
  J := q.J ⊕ r.J
  group := Sum.elim q.group (fun j => r.group j \ q.support)
  label := Sum.elim q.label r.label
  disj := by
    rintro (i|i) (j|j) h
    · exact q.disj (fun e => h (congrArg _ e))
    · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (q.mem_support i hi)
    · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (q.mem_support j hj)
    · exact (r.disj (fun e => h (congrArg _ e))).mono sdiff_subset sdiff_subset
  clique := by
    rintro (j|j)
    · exact q.clique j
    · exact fun i hi k hk hik => r.clique j i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1 hik

theorem append_energy (x y : K → D.E) (hi : ∀ i ∈ q.support, y i = 0)
    (ho : ∀ i ∉ q.support, y i = x i) :
    (q.append r).energy x = q.energy x + r.energy y := by
  change (∑ j : q.J ⊕ r.J, (q.append r).mass x j ^ 2) = _
  rw [Fintype.sum_sum_type]
  congr 1
  refine sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  change ∑ i ∈ r.group j \ q.support, D.p (r.label j) (x i)^4 = _
  calc
    _ = ∑ i ∈ r.group j \ q.support, D.p (r.label j) (y i)^4 :=
      sum_congr rfl fun i h => by rw [ho _ (mem_sdiff.mp h).2]
    _ = _ := sum_subset sdiff_subset fun i h hn => by
      have hh : i ∈ q.support := by_contra (fun he => hn (mem_sdiff.mpr ⟨h,he⟩))
      simp [hi i hh, Coordinate.p]

theorem continuous_energy : Continuous q.energy := by
  unfold energy mass Coordinate.p
  refine continuous_finsetSum _ fun j _ => Continuous.pow (continuous_finsetSum _ fun i _ => ?_) 2
  exact ((D.eval (q.label j)).continuous.comp ((continuous_apply i).sup (continuous_apply i).neg)).pow 4

end Test

namespace Arrays

def head (s : Finset K) (x : Arrays c) := ∑ i ∈ s, insert c i (x.val i)

theorem head_eq (s : Finset K) (x : Arrays c) (i : K) :
    (head s x).val i = if i ∈ s then x.val i else 0 := by
  simp only [head, val_sum, Finset.sum_apply, insert_val, Pi.single_apply]
  simp

theorem outside (x : Arrays c) (q : Test c) {M δ : ℝ} (hd : 0 ≤ δ)
    (hm : ∀ r : Test c, r.energy x.val ≤ M) (hq : M - δ^8 ≤ q.energy x.val) :
    ‖x - head q.support x‖ ≤ δ := by
  refine norm_le_of_energy hd fun r => ?_
  have h := hm (q.append r)
  rw [q.append_energy r x.val (x - head q.support x).val] at h
  · linarith
  · intro i hi
    simp [head_eq, hi]
  · intro i hi
    simp [head_eq, hi]

theorem head_add (s : Finset K) (x y : Arrays c) :
    head s (x+y) = head s x + head s y := by
  simp [head, sum_add_distrib]

theorem head_null (s : Finset K) (v : ℕ → Arrays c)
    (ht : ∀ i, Tendsto (fun j => (v j).val i) atTop (𝓝 0)) :
    Tendsto (fun j => head s (v j)) atTop (𝓝 0) := by
  simpa only [sum_const_zero, head] using tendsto_finsetSum
    (f := fun i j => insert c i ((v j).val i)) (a := fun _ => 0) s
    (fun i _ => by simpa [Function.comp_def] using ((insert c i).continuous.tendsto 0).comp (ht i))


theorem norm_null (v : ℕ → Arrays c) (C : ℝ)
    (hb : ∀ s : Finset ℕ, ‖∑ j ∈ s, v j‖ ≤ C)
    (ht : ∀ i, Tendsto (fun j => (v j).val i) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  let S := {r : ℝ | ∃ (s : Finset ℕ) (q : Test c), q.energy (∑ j ∈ s, v j).val = r}
  have hs : S.Nonempty := ⟨_, ∅, Test.atoms c ∅, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨C^8, ?_⟩
    rintro _ ⟨s,q,rfl⟩
    exact (energy_le _ q).trans (pow_le_pow_left₀ (norm_nonneg _) (hb s) 8)
  let M := sSup S
  have hm (s : Finset ℕ) (q : Test c) : q.energy (∑ j ∈ s, v j).val ≤ M :=
    le_csSup hbdd ⟨s,q,rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨_, ⟨s,q,rfl⟩, hq⟩ := exists_lt_of_lt_csSup hs
    (show M - δ^8 < M from sub_lt_self _ (by positivity))
  let x := ∑ j ∈ s, v j
  have ht' : Tendsto (fun j => (x + v j).val) atTop (𝓝 x.val) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [add_zero, val_add, Pi.add_apply] using (tendsto_const_nhds (x := x.val i)).add (ht i)
  have he := q.continuous_energy.continuousAt.tendsto.comp ht'
  have hn : ∀ᶠ j in atTop, j ∉ s := by
    filter_upwards [eventually_gt_atTop (s.sup id)] with j hj
    exact fun h => (not_le_of_gt hj) (le_sup (f := id) h)
  filter_upwards [hn, he.eventually_const_lt hq, Metric.tendsto_nhds.mp
    (head_null q.support v ht) δ hd] with j hj hq' hv
  have hb' (r : Test c) : r.energy (x + v j).val ≤ M := by
    simpa only [sum_insert hj, add_comm (v j), x] using hm (Insert.insert j s) r
  have hx := outside x q hd.le (hm s) hq.le
  have hx' := outside (x + v j) q hd.le hb' hq'.le
  rw [dist_zero_right] at hv ⊢
  let a := x + v j - head q.support (x + v j)
  let b := x - head q.support x
  have ha : a - b + head q.support (v j) = v j := by
    unfold a b
    rw [head_add]
    abel
  calc
    ‖v j‖ = ‖a - b + head q.support (v j)‖ := by rw [ha]
    _ ≤ ‖a - b‖ + ‖head q.support (v j)‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖head q.support (v j)‖ := add_le_add_left (norm_sub_le _ _) _
    _ < ε := by
      change ‖a‖ ≤ δ at hx'
      change ‖b‖ ≤ δ at hx
      unfold δ at *
      linarith

end Arrays
end BL.A3

