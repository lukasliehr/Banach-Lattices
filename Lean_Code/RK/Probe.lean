import Lean_Code.RK.Tile

/-! # Row tests and their limits on selected subsequences -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

structure Probe where
  s : Vertex Tgt
  l : ℕ → ℕ
  inc : StrictMono l
  f : ℕ → Vertex Tgt → Bool

def sampleIndices (b : Bits) : ℕ → ℕ := (Q5.Select.path_sequence b).choose

theorem sample_inc (b : Bits) : StrictMono (sampleIndices b) :=
  (Q5.Select.path_sequence b).choose_spec.1

theorem sample_mem (b : Bits) (n) : sampleIndices b n ∈ Q5.Select.path b :=
  (Q5.Select.path_sequence b).choose_spec.2 n

def branchUF (b : Bits) : Ultrafilter ℕ :=
  (Ultrafilter.of (atTop : Filter ℕ)).map (sampleIndices b)

theorem branch_le (b : Bits) : (branchUF b : Filter ℕ) ≤ atTop := by
  rw [branchUF,Ultrafilter.coe_map]
  exact ((sample_inc b).tendsto_atTop.mono_left (Ultrafilter.of_le _))

theorem branch_mem (b : Bits) : ∀ᶠ k in (branchUF b : Filter ℕ), k ∈ Q5.Select.path b :=
  Ultrafilter.mem_map.mpr (Eventually.of_forall (sample_mem b))

namespace Probe
variable (P : Probe)

def eval (k : ℕ) (x : Y Tgt) :=
  ∑ i : K (P.l k), if P.f k (child P.s (P.l k) i) then x (child P.s (P.l k) i) else 0

theorem eval_le (k : ℕ) (x : Y Tgt) :
    |P.eval k x| ≤ rowSum x P.s (P.l k) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem eval_mono (k : ℕ) : Monotone (P.eval k) := by
  intro x y he
  apply sum_le_sum
  intro i _
  split
  · exact Y.le_def.mp he _
  · exact le_rfl

theorem eval_add (k) (x y : Y Tgt) : P.eval k (x+y) = P.eval k x + P.eval k y := by
  unfold eval
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem eval_smul (k) (r : ℝ) (x : Y Tgt) : P.eval k (r • x) = r * P.eval k x := by
  unfold eval
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem eval_sum {ι : Type*} (k) (s : Finset ι) (f : ι → Y Tgt) :
    P.eval k (∑ i ∈ s, f i) = ∑ i ∈ s, P.eval k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,P.eval_add,ih]

theorem limit_exists (b : Bits) (x : Y Tgt) :
    ∃ a : ℝ, Tendsto (fun k => P.eval k x) (branchUF b : Filter ℕ) (𝓝 a) := by
  let g := fun k => P.eval k x
  have he : Set.Icc (-‖x‖) ‖x‖ ∈ (branchUF b).map g :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun k =>
      abs_le.mp ((P.eval_le k x).trans (x.row_le _ _)))
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ he
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a,ha⟩

def val (b : Bits) (x : Y Tgt) : ℝ := (P.limit_exists b x).choose

theorem limit (b : Bits) (x : Y Tgt) :
    Tendsto (fun k => P.eval k x) (branchUF b : Filter ℕ) (𝓝 (P.val b x)) :=
  (P.limit_exists b x).choose_spec

def Λ (b : Bits) : Y Tgt →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := P.val b
    map_add' := by
      intro x y
      apply tendsto_nhds_unique (P.limit b (x+y))
      simp only [P.eval_add]
      exact (P.limit b x).add (P.limit b y)
    map_smul' := by
      intro r x
      apply tendsto_nhds_unique (P.limit b (r • x))
      simp only [P.eval_smul]
      exact (P.limit b x).const_mul r } 1 (fun x => by
        change ‖P.val b x‖ ≤ 1 * ‖x‖
        rw [Real.norm_eq_abs,one_mul]
        exact le_of_tendsto (P.limit b x).abs
          (Eventually.of_forall fun k => (P.eval_le k x).trans (x.row_le ..)))

def L (b : Bits) : Y Tgt →L[ℝ] ℝ := (P.Λ b).comp delta.toContinuousLinearMap

theorem limit_L (b : Bits) (x : Y Tgt) :
    Tendsto (fun k => P.eval k (delta x)) (branchUF b : Filter ℕ) (𝓝 (P.L b x)) :=
  P.limit b (delta x)

theorem zero_raw (b : Bits) {x : Y Tgt} (h : x ∈ raw Tgt) : P.Λ b x = 0 := by
  have he := (raw_row_null h P.s).comp P.inc.tendsto_atTop
  have ht := le_of_tendsto_of_tendsto ((P.limit b x).abs) (he.mono_left (branch_le b))
    (Eventually.of_forall fun k => P.eval_le k x)
  exact abs_nonpos_iff.mp ht

theorem zero_U (b : Bits) {x : Y Tgt} (h : x ∈ U Tgt) : P.L b x = 0 :=
  P.zero_raw b (mem_U.mp h)

theorem shift_bound (b : Bits) (x : Y Tgt) : |P.Λ b (shift x)| ≤ 1/4 * |x P.s| :=
  le_of_tendsto (P.limit b _).abs (Eventually.of_forall fun k =>
    (P.eval_le k _).trans_eq (shift_row x _ _))

theorem Λ_null (b : Bits) (y : ℕ → Y Tgt) (hl : Tendsto (fun n => P.L b (y n)) atTop (𝓝 0))
    (hy : Tendsto (fun n => y n P.s) atTop (𝓝 0)) :
    Tendsto (fun n => P.Λ b (y n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => P.Λ b (shift (y n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => 1/4 * |y n P.s|)
    · exact fun n => by rw [Real.norm_eq_abs]; exact P.shift_bound b _
    · simpa using hy.abs.const_mul (1/4:ℝ)
  have he (n) : P.L b (y n) + P.Λ b (shift (y n)) = P.Λ b (y n) := by
    simp [L,delta_eq]
  rw [← zero_add (0:ℝ)]
  exact (hl.add ht).congr fun n => he n

end Probe
end BL.RK
