import Lean_Code.CM.General.Fixed
import Lean_Code.CM.General.Ideals

/-! # General Calderón couples and algebraic sums of lattice ideals

* `fixedInputGeneral` treats arbitrary Banach presentations, via a closed
  space of operator triples and an ℓ¹ family of outputs.
* `idealSum` equips the actual algebraic sum of two ideals in a common
  vector lattice with the complete norm K(1,·).
* `fixedInputIdeals` starts with algebraic operators bounded on the
  individual ideals. It requires no topology on the ambient vector lattice.
-/

open Filter Topology Set
noncomputable section
namespace BL.CM

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A purely algebraic operator on the sum sends the copy of the
endpoint into itself, with the indicated bound in its own norm. -/
def EndpointBound (i : A →ₗ[ℝ] E) (T : E →ₗ[ℝ] E) (C : ℝ) : Prop :=
  ∀ a : A, ∃ b : A, T (i a) = i b ∧ ‖b‖ ≤ C * ‖a‖

theorem EndpointBound.bundle {i : A →ₗ[ℝ] E} (hi : Function.Injective i)
    {T : E →ₗ[ℝ] E} {C : ℝ} (h : EndpointBound i T C) :
    ∃ U : A →L[ℝ] A, ∀ a, T (i a) = i (U a) := by
  choose u hu hb using h
  let L : A →ₗ[ℝ] A :=
    { toFun := u
      map_add' := fun a b => hi (by rw [← hu,map_add,map_add,map_add,hu,hu])
      map_smul' := fun c a => hi (by
        rw [← hu,map_smul,map_smul,map_smul,hu]
        rfl) }
  exact ⟨L.mkContinuous C hb,hu⟩

end Algebra

section WithNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace E]

private theorem raw_fixed_input (i : A →ₗ[ℝ] E) (j : B →ₗ[ℝ] E)
    (hi : Function.Injective i) (hj : Function.Injective j) (hs : SpansSum i j)
    (hn : ∀ z, ‖z‖ = KGeneral i j 1 z)
    (hcal : ∀ x y, (∀ t : ℝ, 0 < t → KGeneral i j t y ≤ KGeneral i j t x) →
      ∃ (T : E →ₗ[ℝ] E) (c : ℝ), T x = y ∧ EndpointBound i T c ∧ EndpointBound j T c)
    (x : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, (∀ t : ℝ, 0 < t → KGeneral i j t y ≤ KGeneral i j t x) →
      ∃ T : E →ₗ[ℝ] E, T x = y ∧ EndpointBound i T C ∧ EndpointBound j T C := by
  let L := i.mkContinuous 1 (General.left_contracts hn)
  let R := j.mkContinuous 1 (General.right_contracts hn)
  have hc (z y : E) (h : ∀ t : ℝ, 0 < t → KGeneral L R t y ≤ KGeneral L R t z) :
      ∃ U V, ∃ T : E →L[ℝ] E, SendsGeneral L R z y U V T := by
    obtain ⟨T,_,ht,h₁,h₂⟩ := hcal z y h
    obtain ⟨U,hu⟩ := h₁.bundle hi
    obtain ⟨V,hv⟩ := h₂.bundle hj
    obtain ⟨T',ht',_⟩ := General.bundle (x := z) (y := y) (T := T) (U := U) (V := V)
      hn hs ⟨hu,hv,ht⟩
    exact ⟨U,V,T',ht'⟩
  obtain ⟨C,hC,h⟩ := fixedInputGeneral L R hs hc x
  refine ⟨C,hC,fun y hy => ?_⟩
  obtain ⟨U,V,T,⟨hu,hv,ht⟩,hb⟩ := h y hy
  exact ⟨T.toLinearMap,ht,
    fun a => ⟨U a,hu a,U.le_of_opNorm_le ((le_max_left ..).trans hb) a⟩,
    fun b => ⟨V b,hv b,V.le_of_opNorm_le ((le_max_right ..).trans hb) b⟩⟩

end WithNorm

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Lattice W] [IsOrderedAddMonoid W]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [HasSolidNorm A]
    [CompleteSpace B] [Lattice B] [HasSolidNorm B]
    (i : A →ₗ[ℝ] W) (j : B →ₗ[ℝ] W) (hi : IdealEmbedding i) (hj : IdealEmbedding j)

omit [CompleteSpace A] [CompleteSpace B] [IsOrderedAddMonoid W]
  [IsOrderedAddMonoid A] [HasSolidNorm A] [HasSolidNorm B] [Lattice B] in
private theorem inj_left (hi : IdealEmbedding i) : Function.Injective (sumLeft i j) :=
  fun _ _ h => hi.injective (congrArg Subtype.val h)

omit [CompleteSpace A] [CompleteSpace B] [IsOrderedAddMonoid W]
  [IsOrderedAddMonoid A] [HasSolidNorm A] [HasSolidNorm B] [Lattice A] in
private theorem inj_right (hj : IdealEmbedding j) : Function.Injective (sumRight i j) :=
  fun _ _ h => hj.injective (congrArg Subtype.val h)

include hi hj

/-- The infimum of the decomposition costs is a complete norm on the
ordinary submodule sum. Both canonical inclusions are contractive, and the
presentation yields the original K-functional at every parameter. -/
theorem idealSum :
    let N := General.sumNorm _ _ (spans_sum i j) (hi.separate hj)
    let _ := N.toNormedAddCommGroup
    let _ := General.sumSpace _ _ (spans_sum i j) (hi.separate hj)
    CompleteSpace (SumCarrier i j) ∧
      ∃ (L : A →L[ℝ] SumCarrier i j) (R : B →L[ℝ] SumCarrier i j),
        (∀ a, L a = sumLeft i j a) ∧ (∀ b, R b = sumRight i j b) ∧
        Function.Injective L ∧ Function.Injective R ∧ SpansSum L R ∧
        ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
        (∀ z : SumCarrier i j, ‖z‖ = KGeneral i j 1 z.val) ∧
        ∀ t : ℝ, ∀ z : SumCarrier i j, KGeneral L R t z = KGeneral i j t z.val := by
  let N := General.sumNorm _ _ (spans_sum i j) (hi.separate hj)
  let _ := N.toNormedAddCommGroup
  let _ := General.sumSpace _ _ (spans_sum i j) (hi.separate hj)
  have hn (z : SumCarrier i j) : ‖z‖ = KGeneral (sumLeft i j) (sumRight i j) 1 z := rfl
  let L := (sumLeft i j).mkContinuous 1 (General.left_contracts hn)
  let R := (sumRight i j).mkContinuous 1 (General.right_contracts hn)
  exact ⟨General.complete (spans_sum i j) hn,L,R,
    fun _ => rfl,fun _ => rfl,inj_left i j hi,inj_right i j hj,spans_sum i j,
    L.opNorm_le_bound zero_le_one (General.left_contracts hn),
    R.opNorm_le_bound zero_le_one (General.right_contracts hn),
    fun z => k_sum i j 1 z,k_sum i j⟩

/-- For lattice ideals the operator on the algebraic sum need only be
bounded on the two endpoints. The output-dependent bounds in the
hypothesis can be replaced by one bound for each fixed input. -/
theorem fixedInputIdeals
    (hcal : ∀ x y : SumCarrier i j,
      (∀ t : ℝ, 0 < t → KGeneral i j t y.val ≤ KGeneral i j t x.val) →
        ∃ (T : SumCarrier i j →ₗ[ℝ] SumCarrier i j) (c : ℝ), T x = y ∧
          EndpointBound (sumLeft i j) T c ∧ EndpointBound (sumRight i j) T c)
    (x : SumCarrier i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : SumCarrier i j,
      (∀ t : ℝ, 0 < t → KGeneral i j t y.val ≤ KGeneral i j t x.val) →
        ∃ T : SumCarrier i j →ₗ[ℝ] SumCarrier i j, T x = y ∧
          EndpointBound (sumLeft i j) T C ∧ EndpointBound (sumRight i j) T C := by
  let N := General.sumNorm _ _ (spans_sum i j) (hi.separate hj)
  let _ := N.toNormedAddCommGroup
  let _ := General.sumSpace _ _ (spans_sum i j) (hi.separate hj)
  have hn (z : SumCarrier i j) : ‖z‖ = KGeneral (sumLeft i j) (sumRight i j) 1 z := rfl
  let _ := General.complete (spans_sum i j) hn
  have hc (z y : SumCarrier i j)
      (h : ∀ t : ℝ, 0 < t → KGeneral (sumLeft i j) (sumRight i j) t y ≤
        KGeneral (sumLeft i j) (sumRight i j) t z) :=
    hcal z y (fun t ht => by simpa only [k_sum] using h t ht)
  obtain ⟨C,hC,h⟩ := raw_fixed_input _ _ (inj_left i j hi) (inj_right i j hj)
    (spans_sum i j) hn hc x
  exact ⟨C,hC,fun y hy => h y (fun t ht => by simpa only [k_sum] using hy t ht)⟩

end BL.CM
