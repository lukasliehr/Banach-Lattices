import Lean_Code.Dyadic.Basis.Cube

/-! # Automatic continuity of coordinates and a complemented embedding for frames -/

open Filter Topology Classical
noncomputable section

namespace BL.Q6

variable {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pointwise summation of a family of operators with uniformly bounded
finite sums. -/
theorem sumMap (A : ι → X →L[ℝ] Y) (ha : ∀ x : X, Summable (fun i => A i x))
    {C : ℝ} (hb : ∀ s : Finset ι, ∀ x : X, ‖∑ i ∈ s, A i x‖ ≤ C * ‖x‖) :
    ∃ T : X →L[ℝ] Y, ∀ x, HasSum (fun i => A i x) (T x) := by
  let L : X →ₗ[ℝ] Y := {
    toFun x := ∑' i, A i x
    map_add' x y := by simpa only [map_add] using (ha x).tsum_add (ha y)
    map_smul' c x := by simpa only [map_smul,RingHom.id_apply] using (ha x).tsum_const_smul c }
  have h (x) : HasSum (fun i => A i x) (L x) := (ha x).hasSum
  have hn (x) : ‖L x‖ ≤ C * ‖x‖ :=
    le_of_tendsto (h x).norm (Eventually.of_forall fun s => hb s x)
  exact ⟨L.mkContinuous C hn,h⟩

variable [CompleteSpace X]

/-- The synthesis map on the coefficient space of a basis is a
continuous linear isomorphism by the bounded inverse theorem. -/
theorem basis_iff (v : ι → X) :
    basis v ↔ ∃ b : UnconditionalSchauderBasis ι ℝ X, b.basis = v := by
  refine ⟨fun h => ?_,?_⟩
  · have hn := h.ne_zero
    let B := Cube.schauder v hn
    let R := Cube.synth v
    have hr (i : ι) : R (B i) = v i := Cube.synth_e v i
    have hs (x : Cube.space v) : HasSum (fun i => B.coord i x • v i) (R x) := by
      simpa only [map_smul,hr] using (B.expansion x).mapL R
    have hi : Function.Injective R := by
      intro x y he
      have hy := hs y
      rw [← he] at hy
      have heq : (fun i => B.coord i x) = fun i => B.coord i y :=
        (h (R x)).unique (hs x) hy
      exact (B.expansion x).unique (by simpa only [fun i => congrFun heq i] using B.expansion y)
    have ho : Function.Surjective R := by
      intro x
      obtain ⟨a,ha,_⟩ := h x
      obtain ⟨y,hy⟩ := Cube.lift_sum v ha.summable
      refine ⟨y,HasSum.unique ?_ ha⟩
      simpa only [map_smul,show ∀ i, R (Cube.e v i) = v i from Cube.synth_e v] using hy.mapL R
    have hker : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
    have hrng : R.range = ⊤ := LinearMap.range_eq_top.mpr ho
    let e := ContinuousLinearEquiv.ofBijective R hker hrng
    have hev (i) : e.symm (v i) = B i := e.symm_apply_eq.mpr (hr i).symm
    refine ⟨⟨v,fun i => (B.coord i).comp e.symm.toContinuousLinearMap,?_,?_⟩,rfl⟩
    · intro i j
      change B.coord i (e.symm (v j)) = _
      rw [hev,B.ortho]
    · intro x
      change HasSum (fun i => B.coord i (e.symm x) • v i) x
      have hh := hs (e.symm x)
      rwa [show R (e.symm x) = x from e.apply_symm_apply x] at hh
  · rintro ⟨b,rfl⟩
    exact basis_of_schauder b

private theorem embed_nat (v : ℕ → X) (a : ℕ → X →L[ℝ] ℝ)
    (hv : ∀ i, v i ≠ 0) (hd : ∀ x, HasSum (fun i => a i x • v i) x)
    {C : ℝ} (hb : ∀ s : Finset ℕ, ∀ x : X, ‖∑ i ∈ s, a i x • v i‖ ≤ C * ‖x‖) :
    Embeds X := by
  let A := fun i => (a i).smulRight (Cube.e v i)
  have h (x) : Summable (fun i => A i x) := Cube.lift_sum v (hd x).summable
  have hn (s : Finset ℕ) (x : X) : ‖∑ i ∈ s, A i x‖ ≤ 2 * C * ‖x‖ := by
    rw [mul_assoc]
    exact Cube.atom_bound v s (fun i => a i x) (fun t _ => hb t x)
  obtain ⟨J,hJ⟩ := sumMap A h hn
  refine ⟨Cube.space v,inferInstance,inferInstance,inferInstance,Cube.schauder v hv,
    Cube.one v hv,J,Cube.synth v,?_⟩
  intro x
  apply HasSum.unique _ (hd x)
  simpa only [A,ContinuousLinearMap.smulRight_apply,map_smul,Cube.synth_e] using
    (hJ x).mapL (Cube.synth v)

/-- A countable rank-one frame whose finite subset sums are uniformly
bounded and whose expansion holds on a dense set. Zero terms are allowed.
An injection into the naturals and unused coordinates give a basis
indexed by all of ℕ, even for a finite frame. -/
theorem embedding [Countable ι] (v : ι → X) (a : ι → X →L[ℝ] ℝ)
    (hd : Dense {x | HasSum (fun i => a i x • v i) x}) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ s : Finset ι, ∀ x : X, ‖∑ i ∈ s, a i x • v i‖ ≤ C * ‖x‖) :
    Embeds X := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · let w : ℕ → X × ℝ := fun _ => (0,1)
    have hw (i) : w i ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
    exact ⟨Cube.space w,inferInstance,inferInstance,inferInstance,Cube.schauder w hw,
      Cube.one w hw,0,0,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  obtain ⟨w,hw⟩ := exists_ne (0 : X)
  let u := Function.extend e (fun i => if v i = 0 then w else v i) (fun _ => w)
  let f := Function.extend e (fun i => if v i = 0 then (0 : X →L[ℝ] ℝ) else a i) 0
  have hu (n) : u n ≠ 0 := by
    by_cases hn : n ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hn
      unfold u
      rw [he.extend_apply]
      split <;> assumption
    · unfold u
      rw [Function.extend_apply' _ _ _ hn]
      exact hw
  have hz (x : X) (n) (hn : n ∉ Set.range e) : f n x • u n = 0 := by
    unfold f
    rw [Function.extend_apply' _ _ _ hn]
    exact zero_smul ℝ _
  have hei (x : X) (i) : f (e i) x • u (e i) = a i x • v i := by
    unfold f u
    rw [he.extend_apply,he.extend_apply]
    split <;> simp_all only [zero_apply,zero_smul,smul_zero]
  apply embed_nat u f hu (C := C)
  · intro x
    apply (he.hasSum_iff (hz x)).mp
    change HasSum (fun i => f (e i) x • u (e i)) x
    simp only [hei]
    exact hasSum_of_dense (fun i => (a i).smulRight (v i)) hc hb hd (fun _ h => h) x
  · intro s x
    rw [← Finset.sum_preimage e s he.injOn (fun n => f n x • u n) (fun n _ => hz x n)]
    simp only [hei]
    exact hb _ _

end BL.Q6
