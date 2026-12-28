import Lean_Code.Preduals.Array.Goldstine
import Lean_Code.Preduals.Array.Estimates

/-!
# An isometric predual of the colored array space

Restricted evaluation has weak-star dense image on each ball. Each finite test
is weak-star lower semicontinuous in the coordinates. Consequently elements of
the dual of the coordinate span satisfy all the defining bounds of the array.
-/

open Filter Topology Set TopologicalSpace
noncomputable section

namespace BL.A3.Arrays
variable {D : Coordinate} {K : Type} (c : Coloring D K)

def component (i : K) (z : D.F) : StrongDual ℝ (Arrays c) :=
  ((ContinuousLinearMap.apply ℝ ℝ z).comp D.toDual.toLinearIsometry.toContinuousLinearMap).comp
    (proj c i)

theorem component_bound (i : K) (z : D.F) : ‖component c i z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖D.toDual (x.val i) z‖ ≤ _
  rw [mul_comm]
  apply ((D.toDual (x.val i)).le_opNorm z).trans
  rw [D.toDual.norm_map]
  exact mul_le_mul_of_nonneg_right (coord_le x i) (norm_nonneg z)

def spanEval := (Submodule.span ℝ {g | ∃ i z, component c i z = g}).topologicalClosure

def Pre := ↥(spanEval c)

instance : NormedAddCommGroup (Pre c) :=
  inferInstanceAs (NormedAddCommGroup ↥(spanEval c))
instance : NormedSpace ℝ (Pre c) :=
  inferInstanceAs (NormedSpace ℝ ↥(spanEval c))
instance : CompleteSpace (Pre c) :=
  inferInstanceAs (CompleteSpace ↥(Submodule.span ℝ {g | ∃ i z, component c i z = g}).topologicalClosure)

def emb : Pre c →ₗᵢ[ℝ] StrongDual ℝ (Arrays c) :=
  ⟨(spanEval c).subtype, fun _ => rfl⟩

def generator (i : K) : D.F →L[ℝ] Pre c := by
  let L : D.F →ₗ[ℝ] Pre c := {
    toFun z := (show ↥(spanEval c) from
      ⟨component c i z, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,z,rfl⟩)⟩)
    map_add' x y := by
      apply (emb c).injective
      exact ContinuousLinearMap.ext fun a => map_add (D.toDual (a.val i)) _ _
    map_smul' t x := by
      apply (emb c).injective
      exact ContinuousLinearMap.ext fun a => map_smul (D.toDual (a.val i)) t x }
  exact L.mkContinuous 1 fun x => by rw [one_mul]; exact component_bound c i x

theorem gen_dense : Dense (↑(Submodule.span ℝ {g : Pre c | ∃ i z, generator c i z = g}) :
    Set (Pre c)) := by
  intro g
  let S := {g : Pre c | ∃ i z, generator c i z = g}
  have he : emb c '' S = {g | ∃ i z, component c i z = g} := by
    ext y
    constructor
    · rintro ⟨g, ⟨i,z,rfl⟩, rfl⟩
      exact ⟨i,z,rfl⟩
    · rintro ⟨i,z,rfl⟩
      exact ⟨generator c i z, ⟨i,z,rfl⟩,rfl⟩
  rw [(emb c).isometry.isEmbedding.closure_eq_preimage_closure_image]
  change emb c g ∈ closure ((emb c).toLinearMap '' ↑(Submodule.span ℝ S))
  rw [← Submodule.map_coe, Submodule.map_span, show (emb c).toLinearMap '' S = _ from he]
  exact (show ↥(spanEval c) from g).property

def recover (φ : WeakDual ℝ (Pre c)) (i : K) : D.E :=
  D.toDual.symm (φ.toStrongDual.comp (generator c i))

theorem recover_eval (x : Arrays c) : recover c (weakEval (emb c) x) = x.val := by
  funext i
  exact D.toDual.symm_apply_apply (x.val i)



theorem p_lsc (h : D.H) (i : K) :
    LowerSemicontinuous (fun φ => D.p h (recover c φ i)) := by
  let g (φ : WeakDual ℝ (Pre c)) := StrongDual.toWeakDual (φ.toStrongDual.comp (generator c i))
  have hg : Continuous g := WeakDual.continuous_of_continuous_eval fun z =>
    WeakDual.eval_continuous (generator c i z)
  exact (D.p_lsc h).comp hg

private theorem lsc_pow {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (n : ℕ) (hf : LowerSemicontinuous f) (hn : ∀ x, 0 ≤ f x) :
    LowerSemicontinuous (fun x => f x ^ n) := by
  have hc : Continuous (fun t : ℝ => max t 0 ^ n) := by fun_prop
  have he : Monotone (fun t : ℝ => max t 0 ^ n) := fun x y h =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) n
  simpa only [Function.comp_def, max_eq_left (hn _)] using hc.comp_lowerSemicontinuous hf he

theorem energy_lsc (q : Test c) :
    LowerSemicontinuous (fun φ => q.energy (recover c φ)) := by
  apply lowerSemicontinuous_sum (f := fun j φ => q.mass (recover c φ) j ^ 2)
  intro j _
  apply lsc_pow 2 _ (fun φ => q.mass_nn (recover c φ) j)
  exact lowerSemicontinuous_sum (f := fun i φ => D.p (q.label j) (recover c φ i) ^ 4)
    fun i _ => lsc_pow 4 (p_lsc c _ _) (fun _ => D.p_nonneg _ _)

theorem recover_bound (f : StrongDual ℝ (Pre c)) (q : Test c) :
    q.energy (recover c (StrongDual.toWeakDual f)) ≤ ‖f‖ ^ 8 := by
  refine closure_minimal ?_ ((energy_lsc c q).isClosed_preimage (‖f‖ ^ 8))
    (ball_dense (emb c) f)
  rintro _ ⟨x, hx, rfl⟩
  change q.energy (recover c (weakEval (emb c) x)) ≤ _
  rw [recover_eval]
  exact ((norm_le_iff x _ (norm_nonneg f)).mp (mem_closedBall_zero_iff.mp hx)) q

def inverse (f : StrongDual ℝ (Pre c)) : Arrays c :=
  (show ↥(finiteTests c) from
    ⟨recover c (StrongDual.toWeakDual f), ‖f‖, fun q =>
      le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (norm_nonneg f)
        ((q.size_pow _).le.trans (recover_bound c f q))⟩)

theorem eval_inverse (f : StrongDual ℝ (Pre c)) : evaluation (emb c) (inverse c f) = f := by
  apply ContinuousLinearMap.ext_on (gen_dense c)
  rintro _ ⟨i,z,rfl⟩
  change D.toDual (D.toDual.symm (f.comp (generator c i))) z = _
  rw [D.toDual.apply_symm_apply]
  rfl

theorem inverse_eval (x : Arrays c) : inverse c (evaluation (emb c) x) = x :=
  ext fun i => congrFun (recover_eval c x) i

def duality : Arrays c ≃ₗᵢ[ℝ] StrongDual ℝ (Pre c) :=
  LinearIsometryEquiv.ofBounds
    { evaluation (emb c) with
      invFun := inverse c
      left_inv := inverse_eval c
      right_inv := eval_inverse c }
    (evaluation_le _) (fun f => norm_le_of_energy (norm_nonneg f) (recover_bound c f))

instance : CompleteSpace (Arrays c) :=
  (duality c).toIsometryEquiv.completeSpace_iff.mpr inferInstance

theorem nonseparable [Uncountable K] : ¬ TopologicalSpace.SeparableSpace (Arrays c) := by
  classical
  intro h
  let x (i : K) := insert c i D.state
  have he (i j : K) (hij : i ≠ j) : 1 ≤ dist (x i) (x j) := by
    rw [dist_eq_norm]
    simpa [x, Pi.single_eq_of_ne hij, D.state_norm] using coord_le (x i - x j) i
  have hd := denseRange_denseSeq (Arrays c)
  have he' (i : K) := hd.exists_dist_lt (x i) (show (0:ℝ) < 1 / 2 by norm_num)
  choose u hu using he'
  have hi : Function.Injective u := by
    intro i j hij
    by_contra hn
    have hu' := hu i
    rw [hij] at hu'
    linarith [he i j hn, dist_triangle_right (x i) (x j) (denseSeq _ (u j)), hu j]
  exact not_countable (Function.Injective.countable hi)

end BL.A3.Arrays

