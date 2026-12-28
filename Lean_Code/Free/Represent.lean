import Lean_Code.Free.Represent.Charts
import Lean_Code.Free.Represent.Decomposition
import Lean_Code.Free.Represent.Extend
import Lean_Code.Free.Represent.Positive
import Lean_Code.Free.Represent.Union

/-!
# Realizing the seminorm of a positive functional in concrete L¹

Cut the functional into pieces supported on principal ideals. Each ideal
is represented by continuous coordinates on a compact cube, with all
three-term norm identities realized simultaneously by a finite measure.
Place the finite measures on separate sections, extend each chart in its
seminorm, and sum. The entire measure space stays in the source universe.
-/

open Filter Topology MeasureTheory

namespace BL.F8

universe u

namespace Rep

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X]

private theorem disjoint_norm {ι K : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] (v : ι → Lp ℝ 1 (joint μ))
    (h : ι → ℕ → C(K, ℝ))
    (ht : ∀ i, Tendsto (fun n => inject μ i (h i n)) atTop (𝓝 (v i))) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ = ∑ i ∈ s, ‖v i‖ := by
  have t₁ := (tendsto_finsetSum s (fun i _ => ht i)).norm
  have t₂ := tendsto_finsetSum s (fun i _ => (ht i).norm)
  apply tendsto_nhds_unique_of_eventuallyEq t₁ t₂
  refine Eventually.of_forall (fun n => ?_)
  dsimp only
  rw [norm_sum_inject μ s (fun i => h i n)]
  exact Finset.sum_congr rfl (fun i _ => (norm_inject μ i _).symm)

private theorem assemble {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace (Cube X)] [BorelSpace (Cube X)]
    (f : Form X) (u : ι → X) (g : ι → Form X)
    (hloc : ∀ i, Monotone (g i) ∧ Local (u i) (g i))
    (hs : ∀ x, 0 ≤ x → HasSum (fun i => g i x) (f x))
    (μ : ι → Measure (Cube X)) [∀ i, IsFiniteMeasure (μ i)]
    (hm : ∀ i x y z, BoundedBy (u i) x → BoundedBy (u i) y → BoundedBy (u i) z →
      (∫ p, |coord (u i) x p + coord (u i) y p - coord (u i) z p| ∂μ i) = g i |x+y-z|) :
    ∃ Q : X →L[ℝ] Lp ℝ 1 (joint μ), ∀ x, ‖Q x‖ = f |x| := by
  let H (i : ι) (x : X) := inject μ i (coord (u i) x)
  have he (i : ι) (x y z : X) (hx : BoundedBy (u i) x)
      (hy : BoundedBy (u i) y) (hz : BoundedBy (u i) z) :
      ‖H i x + H i y - H i z‖ = g i |x+y-z| := by
    unfold H
    rw [← map_add, ← map_sub, norm_inject]
    simpa only [ContinuousMap.add_apply, ContinuousMap.sub_apply] using hm i x y z hx hy hz
  choose T a ht using fun i => extend_chart (hloc i).1 (hloc i).2 (H i) (he i)
  apply glue f T
  · intro s x
    exact disjoint_norm μ (fun i => T i x) (fun i n => coord (u i) (a i x n))
      (fun i => (ht i).2 x) s
  · intro x
    exact (hs |x| (abs_nonneg x)).congr_fun (fun i => (ht i).1 x)

variable [PosSMulMono ℝ X]

theorem realization (f : Form X) (hf : Monotone f) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Q : X →L[ℝ] Lp ℝ 1 μ), ∀ x, ‖Q x‖ = f |x| := by
  let : MeasurableSpace (Cube X) := borel (Cube X)
  let : BorelSpace (Cube X) := ⟨rfl⟩
  let : MeasurableSpace (Tag X) := ⊤
  let : MeasurableSingletonClass (Tag X) := ⟨fun _ => trivial⟩
  obtain ⟨u, g, hloc, hs⟩ := decompose f hf
  choose μ hμ using fun i => chart (u i) (hloc i).1 (g i) (hloc i).2.1
  let : ∀ i, IsFiniteMeasure (μ i) := fun i => (hμ i).1
  obtain ⟨Q, hQ⟩ := assemble f u g (fun i => (hloc i).2) hs μ (fun i => (hμ i).2)
  exact ⟨Tag X × Cube X, inferInstance, joint μ, Q, hQ⟩

end Rep

/-- A positive functional on a real Banach lattice is realized by L¹ norms
of a bounded linear map. No separability assumption is needed. -/
theorem represent {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (f : X →L[ℝ] ℝ) (hf : Monotone f) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (Q : X →L[ℝ] MeasureTheory.Lp ℝ 1 μ), ∀ x, ‖Q x‖ = f |x| :=
  Rep.realization f hf

/-- The realization may be chosen to preserve modulus, hence also finite
joins and meets. -/
theorem positiveToL1 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (f : X →L[ℝ] ℝ) (hf : Monotone f) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (Q : X →L[ℝ] MeasureTheory.Lp ℝ 1 μ), (∀ x, Q |x| = |Q x|) ∧ ∀ x, ‖Q x‖ = f |x| := by
  obtain ⟨Ω, m, μ, Q, hQ⟩ := represent f hf
  exact ⟨Ω, m, μ, Rep.make_positive f Q hQ⟩

end BL.F8
