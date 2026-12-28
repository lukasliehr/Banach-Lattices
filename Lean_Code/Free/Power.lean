import Lean_Code.Free.PConvex
import Lean_Code.Free.Upgrade.Majorant
import Lean_Code.Core.Order

/-!
# Lattice p-sums via dual norming forms

The finite inequality used in the product construction is equivalent to the
norm bound on the least upper bound of all scalar dual-ball tests. Here the
least upper bound exists in every complete real normed vector lattice.
-/

open Filter Topology
open scoped ENNReal
noncomputable section
namespace BL.F1

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}

def polar (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : Set (Fin n → ℝ) :=
  {a | ∀ t : Fin n → ℝ, |a ⬝ᵥ t| ≤ ‖WithLp.toLp p t‖}

theorem polar_zero : (0 : Fin n → ℝ) ∈ polar p n := by
  intro t
  simp

theorem polar_compact : IsCompact (polar p n) := by
  have hc : IsClosed (polar p n) := by
    simp only [polar, Set.ofPred_forall]
    exact isClosed_iInter fun t =>
      isClosed_le (continuous_id.dotProduct continuous_const).abs continuous_const
  apply (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hc
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := ha (Pi.single i 1)
  rw [dotProduct_single_one] at h
  change |a i| ≤ ‖PiLp.single (β := fun _ : Fin n => ℝ) p i (1 : ℝ)‖ at h
  rw [PiLp.norm_single, norm_one] at h
  rwa [Real.norm_eq_abs]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

def testValue (v : Fin n → X) (a : Fin n → ℝ) : X := |∑ i, a i • v i|

omit [HasSolidNorm X] in
theorem testValue_le (v : Fin n → X) (a b : Fin n → ℝ) {r : ℝ} (h : dist a b ≤ r) :
    testValue v a ≤ testValue v b + r • ∑ i, |v i| := by
  rw [dist_eq_norm] at h
  rw [testValue, testValue, ← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans ?_)
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine (BL.abs_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← sub_smul]
  refine (Upgrade.abs_smul_le _ _).trans (smul_le_smul_of_nonneg_right ?_ (abs_nonneg _))
  exact (show |a i - b i| ≤ ‖a - b‖ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (a-b) i).trans h

/-- All finite test suprema arising from an admissible matrix. -/
def polys (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Fin n → X) : Set X :=
  {z | ∃ k : ℕ, ∃ hk : 0 < k, ∃ a : Fin k → Fin n → ℝ,
    (∀ i, a i ∈ polar p n) ∧
    z = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
      (fun i => testValue v (a i))}

omit [HasSolidNorm X] in
theorem poly_approx (v : Fin n → X) (r : ℝ) (hr : 0 < r) :
    ∃ z ∈ polys p v, ∀ a ∈ polar p n,
      testValue v a ≤ z + r • ∑ i, |v i| := by
  obtain ⟨s,hs,hfin,hcover⟩ := (polar_compact (n := n) p).finite_cover_balls hr
  have hp := hcover (polar_zero p)
  obtain ⟨u,hu,_⟩ := Set.mem_iUnion₂.mp hp
  let _ := hfin.fintype
  let e := (Fintype.equivFin s).symm
  let k := Fintype.card s
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨u,hu⟩⟩
  let a : Fin k → Fin n → ℝ := fun i => (e i).val
  refine ⟨_, ⟨k, hk, a, fun i => hs (e i).property, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  have he : a i = y := congrArg Subtype.val hi
  refine (testValue_le v x y (Metric.mem_ball.mp hxy).le).trans (add_le_add_left ?_ _)
  rw [← he]
  exact Finset.le_sup' (fun j => testValue v (a j)) (Finset.mem_univ i)


omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem poly_le {v : Fin n → X} {z y : X} (hz : z ∈ polys p v)
    (hy : ∀ a ∈ polar p n, testValue v a ≤ y) : z ≤ y := by
  obtain ⟨k,hk,a,ha,rfl⟩ := hz
  exact Finset.sup'_le _ _ (fun j _ => hy _ (ha j))

variable [CompleteSpace X]

theorem power_exists (v : Fin n → X) :
    ∃ z, IsLUB (testValue v '' polar p n) z ∧ z ∈ closure (polys p v) := by
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz hap using fun i => poly_approx p v (r i) (by unfold r; positivity)
  let u := ∑ i, |v i|
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hab (i j k : ℕ) (h : k ≤ j) : z i - z j ≤ r k • u := by
    refine sub_le_iff_le_add'.mpr ((poly_le _ (hz i) (hap j)).trans (add_le_add_right ?_ _))
    apply smul_le_smul_of_nonneg_right _ hu
    unfold r
    gcongr
  have ht : Tendsto (fun i => r i • u) atTop (𝓝 0) := by
    simpa only [zero_smul] using hr.smul (tendsto_const_nhds (x := u))
  have hc : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun k => ‖r k • u‖) ?_ (by
      simpa only [norm_zero] using ht.norm)
    intro i j k hi hj
    rw [dist_eq_norm]
    have h : |z i - z j| ≤ r k • u := abs_le'.mpr
      ⟨hab i j k hj, by rw [neg_sub]; exact hab j i k hi⟩
    exact norm_le_norm_of_abs_le_abs (h.trans (le_abs_self _))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, ⟨?_, ?_⟩, mem_closure_of_tendsto hx (Eventually.of_forall hz)⟩
  · rintro _ ⟨a,ha,rfl⟩
    have hl := hx.add ht
    rw [add_zero] at hl
    exact ge_of_tendsto hl (Eventually.of_forall fun i => hap i a ha)
  · intro y hy
    exact le_of_tendsto hx (Eventually.of_forall fun i =>
      poly_le p (hz i) (fun a ha => hy (Set.mem_image_of_mem _ ha)))

/-- The order characterization of the lattice p-sum, defined also at infinity. -/
def power (v : Fin n → X) := (power_exists p v).choose

theorem power_isLUB (v : Fin n → X) : IsLUB (testValue v '' polar p n) (power p v) :=
  (power_exists p v).choose_spec.1

theorem pConvex_iff :
    PConvex p X ↔ ∀ (m : ℕ) (v : Fin m → X),
      ‖power p v‖ ≤ ‖WithLp.toLp p (fun i => ‖v i‖)‖ := by
  constructor
  · intro h m v
    have hb : polys p v ⊆ {z | ‖z‖ ≤ ‖WithLp.toLp p (fun i => ‖v i‖)‖} := by
      rintro _ ⟨k,hk,a,ha,rfl⟩
      exact h m k hk v a ha
    exact closure_minimal hb (isClosed_le continuous_norm continuous_const)
      (power_exists p v).choose_spec.2
  · intro h m k hk v a ha
    let s := (Finset.univ : Finset (Fin k))
    have hn : s.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
    let w := s.sup' hn (fun i => testValue v (a i))
    have hw : w ∈ polys p v := ⟨k, hk, a, ha, rfl⟩
    have hw' : 0 ≤ w :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i => testValue v (a i)) hn.choose_spec)
    have hle := poly_le p hw (y := power p v)
      (fun a ha => (power_isLUB p v).1 (Set.mem_image_of_mem _ ha))
    exact (norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg hw').le.trans (hle.trans (le_abs_self _)))).trans (h _ _)

end BL.F1
