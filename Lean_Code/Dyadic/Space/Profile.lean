import Lean_Code.Dyadic.Space.Norm
import Lean_Code.Dyadic.Test

/-!
# Completeness and the coordinate profile of a dyadic function lattice

Each choice of a positive functional at every cell yields a continuous
finite test in L¹. Passing to the supremum at individual cells commutes
with taking the supremum of finite tests.
-/

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace BL.Q8.Spec
variable {P : Spec}

theorem continuous_row (f : P.Pick) : Continuous (fun x => P.row x f) := by
  refine continuous_pi fun i => ?_
  exact (f i).val.continuous.comp (continuous_id.sup continuous_id.neg)

theorem closed_bound (P : Spec) (M : ℝ) : IsClosed {x | P.Bounded x M} := by
  simp only [Bounded, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun f =>
    isClosed_le ((continuous_test s).comp (continuous_row f)) continuous_const

namespace Space

instance : CompleteSpace P.Space := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((toL1 P).lipschitz.cauchySeq_comp hv)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, P.Bounded ((v n).val - x) ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (P.closed_bound ε).mem_of_tendsto
      ((tendsto_const_nhds (x := (v n).val)).sub hx) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hh := hN n hn m hm
    rw [dist_eq_norm] at hh
    exact fun s f => ((v n - v m).bounded s f).trans hh.le
  obtain ⟨n,hn⟩ := (he 1 zero_lt_one).exists
  have hm : x ∈ P.finite := by
    have h := P.finite.sub_mem (v n).member (show (v n).val - x ∈ P.finite from ⟨_,hn⟩)
    simpa only [sub_sub_cancel] using h
  refine ⟨mk P x hm, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [he (ε / 2) (by positivity)] with m h
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_le h) (half_lt_self hε)

def samples (x : P.Space) (i : Cell) :=
  (fun f : StrongDual ℝ IntegrableSpace => f |x.val|) '' P.check i

def b (x : P.Space) (i : Cell) := sSup (x.samples i)

theorem samples_ne (x : P.Space) (i : Cell) : (x.samples i).Nonempty :=
  ⟨_,0,P.zero i,rfl⟩

theorem b_lub (x : P.Space) (i : Cell) : IsLUB (x.samples i) (x.b i) :=
  isLUB_csSup (x.samples_ne i) ⟨2 * ‖x‖, by
    rintro _ ⟨f,hf,rfl⟩
    exact P.check_le x.bounded i _ hf⟩

theorem check_le_b (x : P.Space) {i : Cell} {f : StrongDual ℝ IntegrableSpace}
    (hf : f ∈ P.check i) : f |x.val| ≤ x.b i := (x.b_lub i).1 ⟨f,hf,rfl⟩

theorem b_le (x : P.Space) (i : Cell) {a : ℝ}
    (h : ∀ f ∈ P.check i, f |x.val| ≤ a) : x.b i ≤ a := by
  apply (x.b_lub i).2
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem b_nn (x : P.Space) (i : Cell) : 0 ≤ x.b i :=
  x.check_le_b (P.zero i)

theorem b_bound (x : P.Space) (i : Cell) : x.b i ≤ 2 * ‖x‖ :=
  x.b_le i (P.check_le x.bounded i)


theorem b_mono {x y : P.Space} (h : |x| ≤ |y|) (i : Cell) : x.b i ≤ y.b i :=
  x.b_le i fun _ hg => (P.mono _ _ hg h).trans (y.check_le_b hg)

theorem b_add (x y : P.Space) (i : Cell) : (x+y).b i ≤ x.b i + y.b i := by
  refine b_le _ _ fun g hg => ?_
  rw [val_add]
  exact (P.mono _ _ hg (abs_add_le _ _)).trans ((map_add _ _ _).le.trans
    (add_le_add (x.check_le_b hg) (y.check_le_b hg)))

theorem b_smul (t : ℝ) (x : P.Space) (i : Cell) : (t • x).b i = |t| * x.b i := by
  apply (b_lub _ i).unique
  have he : (t • x).samples i = (fun r => |t| * r) '' x.samples i := by
    unfold samples
    rw [Set.image_image]
    refine Set.image_congr fun f hf => ?_
    let g : P.Pick := Function.update (fun j => ⟨0,P.zero j⟩) i ⟨f,hf⟩
    have hh := congrFun (P.row_smul t x.val g) i
    simpa only [val_smul, row, g, Function.update_self, Pi.smul_apply, smul_eq_mul] using hh
  rw [he]
  exact IsLUB.mul_left (abs_nonneg _) (x.b_lub i)

theorem test_le (x : P.Space) (s : Finset Cell) : test s x.b ≤ ‖x‖ := by
  have hc : x.b ∈ closure (Set.univ.pi x.samples) := by
    rw [closure_pi_set]
    exact fun i _ => (x.b_lub i).mem_closure (x.samples_ne i)
  refine closure_minimal ?_ (isClosed_le (continuous_test s) (continuous_const (y := ‖x‖))) hc
  intro u hu
  choose g hg he using fun i => Set.mem_pi.mp hu i (Set.mem_univ _)
  let f : P.Pick := fun i => ⟨g i,hg i⟩
  have eq : P.row x.val f = u := funext he
  rw [← eq]
  exact x.bounded s f

theorem norm_le_of_test {x : P.Space} {M : ℝ} (hb : ∀ s, test s x.b ≤ M) :
    ‖x‖ ≤ M := by
  refine norm_le fun s f => le_trans (test_mono Finset.Subset.rfl ?_) (hb s)
  intro i _
  rw [abs_of_nonneg (P.row_nn _ _ _), abs_of_nonneg (x.b_nn _)]
  exact x.check_le_b (f i).property

theorem b_norm (x : P.Space) : IsLUB (Set.range (fun s => test s x.b)) ‖x‖ :=
  ⟨by rintro _ ⟨s,rfl⟩; exact test_le _ _, fun _ h => norm_le_of_test fun s => h ⟨s,rfl⟩⟩

end Space

def profile (P : Spec) : Profile P.Space where
  b := Space.b
  nonneg := Space.b_nn
  add := Space.b_add
  smul := Space.b_smul
  norm := Space.b_norm
  tail x := automatic_tail x.b ‖x‖ x.test_le

end BL.Q8.Spec

