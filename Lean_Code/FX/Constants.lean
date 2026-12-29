import Lean_Code.FX.Extension
import Lean_Code.FX.Lower
import Lean_Code.FX.Levi

/-! # Exact positive attainment at all finite widths -/

open BL.Q8
open scoped BL
noncomputable section
namespace BL.FX

namespace Rows.Space

variable {I : Type} [Fintype I] [Nonempty I] (R : Rows I)

def forward : R.Space →L[ℝ] R.Y :=
  LinearMap.mkContinuous
    { toFun := val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by rw [one_mul]; exact x.norm_val)

def backward : R.Y →L[ℝ] R.Space :=
  LinearMap.mkContinuous
    { toFun := ofVal (R := R)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (Fintype.card I : ℝ)
    (fun x => (ofVal (R := R) x).norm_upper)

theorem upper_retr :
    ∃ P : Bidual R.Space →L[ℝ] R.Space, Retr P ∧ (∀ z, 0 ≤ z → 0 ≤ P z) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ) := by
  obtain ⟨T,ht,hp,hn⟩ := unit_extension (E := R.Y) (Bnd.dc fun _ => X.dc)
    (oneVec R).val (oneVec_nonneg R) (unit_norm R) (order_unit R)
  let A := forward R
  let B := backward R
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact x.norm_val
  have hb : ‖B‖ ≤ (Fintype.card I : ℝ) := B.opNorm_le_bound (Nat.cast_nonneg _) fun x =>
    (ofVal (R := R) x).norm_upper
  refine ⟨B.comp (T.comp (second A)), ?_, ?_, ?_⟩
  · intro x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,second_incl,ht _]
    rfl
  · intro z hz
    exact hp _ (second_pos A (fun _ hx => hx) z hz)
  · have H : ‖T.comp (second A)‖ ≤ 1 := (T.opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hn).trans ((second_norm _).trans ha))
    exact (B.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _) H).trans hb)

end Rows.Space

structure Example (n : ℕ) where
  I : Type
  [finite : Fintype I]
  [inh : Nonempty I]
  R : Rows I
  card : Fintype.card I = n
  lower : ∀ P : Bidual R.Space →L[ℝ] R.Space, Retr P → (n : ℝ) ≤ ‖P‖

attribute [instance] Example.finite Example.inh

def build (n : ℕ) (hn : 0 < n) : Example n :=
  Classical.choice (by
    obtain ⟨I,_,_,R,hc,hl⟩ := exists_rows n hn
    exact ⟨{ I := I, R := R, card := hc, lower := hl }⟩)

abbrev Ek (n : ℕ) (hn : 0 < n) := (build n hn).R.Space

/-- Each positive integer occurs as the least norm of a retraction, and a
positive retraction attains the minimum. The order and ball properties use
the same lattice. -/
theorem constants (n : ℕ) (hn : 0 < n) :
    BL.IsDedekindComplete (Ek n hn) ∧ Ball (Ek n hn) ∧
    (∃ e : Ek n hn, BL.Q3.WeakUnit e ∧ ‖e‖ ≤ 1) ∧
    (∀ P : Bidual (Ek n hn) →L[ℝ] Ek n hn, Retr P → (n : ℝ) ≤ ‖P‖) ∧
    ∃ P : Bidual (Ek n hn) →L[ℝ] Ek n hn,
      Retr P ∧ (∀ z, 0 ≤ z → 0 ≤ P z) ∧ ‖P‖ = (n : ℝ) := by
  let D := build n hn
  obtain ⟨P,hP,hpos,hb⟩ := Rows.Space.upper_retr D.R
  rw [D.card] at hb
  exact ⟨Rows.Space.dc D.R, Rows.Space.ball D.R,
    ⟨Rows.Space.weak D.R,Rows.Space.weak_unit D.R,Rows.Space.norm_weak D.R⟩,
    D.lower,P,hP,hpos,le_antisymm hb (D.lower P hP)⟩

end BL.FX
