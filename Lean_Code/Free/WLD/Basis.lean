import Lean_Code.Free.WLD.Defs

/-!
Order-free preliminaries for countable supports. All subspaces are kept
inside one ambient Banach space, including during the cardinal induction.
-/

open Filter Topology Set
noncomputable section

namespace BL.F8
namespace Support

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

def Sparse (D : Set X) : Prop :=
  ∀ f : Dual X, {x : X | x ∈ D ∧ f x ≠ 0}.Countable

def Hull (D : Set X) : Submodule ℝ X := (Submodule.span ℝ D).topologicalClosure

theorem closed (D : Set X) : IsClosed (Hull D : Set X) := isClosed_closure

theorem incl {D : Set X} : D ⊆ Hull D :=
  fun _ hx => subset_closure (Submodule.subset_span hx)

theorem hull_le {D : Set X} {M : Submodule ℝ X} (hm : IsClosed (M : Set X))
    (h : D ⊆ M) : Hull D ≤ M :=
  closure_minimal (Submodule.span_le.mpr h : Submodule.span ℝ D ≤ M) hm

theorem mono {D D' : Set X} (h : D ⊆ D') : Hull D ≤ Hull D' :=
  hull_le (closed _) (h.trans incl)

theorem sparse_mono {D D' : Set X} (h : D ⊆ D') (hd : Sparse D') : Sparse D := by
  intro f
  apply (hd f).mono
  exact fun _ hx => ⟨h hx.1, hx.2⟩

theorem sparse_insert_zero {D : Set X} (h : Sparse D) : Sparse (insert 0 D) := by
  intro f
  apply (h f).mono
  rintro x ⟨hx, hfx⟩
  exact ⟨hx.resolve_left (by rintro rfl; exact hfx (map_zero f)), hfx⟩

theorem normalize {D : Set X} (h : Sparse D) (hd : ∀ x : X, x ∈ Hull D) : WLD X := by
  let c (x : X) := (1 + ‖x‖)⁻¹
  let v (x : X) := c x • x
  have hc (x : X) : 0 < c x := by unfold c; positivity
  have he : D ⊆ Hull (v '' D) := by
    intro x hx
    have hu := (Hull (v '' D)).smul_mem (c x)⁻¹ (incl (mem_image_of_mem v hx))
    rwa [show v x = c x • x from rfl, inv_smul_smul₀ (hc x).ne'] at hu
  refine ⟨v '' D, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : X)) (r := 1)).subset ?_
    rintro _ ⟨x, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (hc x).le]
    unfold c
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_add_of_nonneg_left zero_le_one
  · intro x
    exact hull_le (closed _) he (hd x)
  · intro f
    apply ((h f).image v).mono
    rintro _ ⟨⟨x, hx, rfl⟩, hfx⟩
    exact ⟨x, ⟨hx, fun hz => hfx (by simp [v, hz])⟩, rfl⟩

/-- Two points give the same data on a family of tests. -/
def Agree (F : Set (Dual X)) (x y : X) : Prop := ∀ f ∈ F, f x = f y

theorem agree_sub {F : Set (Dual X)} {x y u v : X} (h : Agree F x y) (k : Agree F u v) :
    Agree F (x - u) (y - v) := by
  intro f hf
  rw [map_sub, map_sub, h f hf, k f hf]

theorem agree_mono {F G : Set (Dual X)} {x y : X} (h : F ⊆ G) (k : Agree G x y) :
    Agree F x y := fun f hf => k f (h hf)

def ann (F : Set (Dual X)) : Submodule ℝ X := ⨅ f : F, f.val.ker

theorem mem_ann {F : Set (Dual X)} {x : X} : x ∈ ann F ↔ ∀ f ∈ F, f x = 0 := by
  rw [ann, Submodule.mem_iInf]
  exact ⟨fun h f hf => h ⟨f, hf⟩, fun h f => h f.val f.property⟩

theorem closed_ann (F : Set (Dual X)) : IsClosed (ann F : Set X) := by
  rw [ann, Submodule.coe_iInf]
  exact isClosed_iInter fun f => f.val.isClosed_ker

/-- A norming family also used to preserve the constraints in Z. -/
structure Norms (Z : Submodule ℝ X) (A : Set X) (F : Set (Dual X)) : Prop where
  norm : ∀ x ∈ Hull A, ∀ y, Agree F x y → ‖x‖ ≤ ‖y‖
  sub : ∀ x ∈ Hull A, ∀ y ∈ Z, Agree F x y → x ∈ Z

theorem Norms.zero {Z : Submodule ℝ X} {A : Set X} {F : Set (Dual X)}
    (hn : Norms Z A F) {x : X} (hx : x ∈ Hull A) (hf : x ∈ ann F) : x = 0 := by
  have h := hn.norm x hx 0 fun f h => (mem_ann.mp hf f h).trans (map_zero f).symm
  exact norm_le_zero_iff.mp (by simpa using h)

variable [CompleteSpace X]

/-- Passing from generators to their closed span in a projection argument.
The projected points of a convergent sequence form a Cauchy sequence by
the norming inequality, so no extension of a partial projection is needed. -/
theorem lift {D A : Set X} {F : Set (Dual X)}
    (hn : ∀ x ∈ Hull A, ∀ y, Agree F x y → ‖x‖ ≤ ‖y‖)
    (h : ∀ x ∈ D, ∃ y ∈ Hull A, Agree F y x) :
    ∀ x ∈ Hull D, ∃ y ∈ Hull A, Agree F y x := by
  have hspan : ∀ x ∈ Submodule.span ℝ D, ∃ y ∈ Hull A, Agree F y x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, (Hull A).zero_mem, fun _ _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, he⟩ := ha
      obtain ⟨v, hv, he'⟩ := hb
      exact ⟨u + v, (Hull A).add_mem hu hv,
        fun f hf => by rw [map_add, map_add, he f hf, he' f hf]⟩
    | smul r a _ ha =>
      obtain ⟨u, hu, he⟩ := ha
      exact ⟨r • u, (Hull A).smul_mem r hu,
        fun f hf => by rw [map_smul, map_smul, he f hf]⟩
  intro x hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (Submodule.span ℝ D : Set X) from hx)
  choose v hv he using fun n => hspan (u n) (hu n)
  have hc : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have h' := hN i hi j hj
    rw [dist_eq_norm] at h'
    exact (hn _ ((Hull A).sub_mem (hv i) (hv j)) _ (agree_sub (he i) (he j))).trans_lt h'
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, (closed A).mem_of_tendsto hy (Eventually.of_forall hv), ?_⟩
  intro f hf
  exact tendsto_nhds_unique ((f.continuous.tendsto _).comp hy)
    (((f.continuous.tendsto _).comp hlim).congr' (Eventually.of_forall fun i => (he i f hf).symm))

end Support
end BL.F8
