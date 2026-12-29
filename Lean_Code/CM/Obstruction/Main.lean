import Lean_Code.CM.Obstruction.Cost
import Lean_Code.CM.Color

/-! A diagonal map from the m-th row to the unweighted row has norm
at least (m+1)/100. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM
namespace Probe.Packet
variable {m : ℕ} {P : Row m →L[ℝ] Row 0} (s : Packet P)

/-- Subtract extensions of the exceptional-band restrictions. This removes
exactly the possible failure of linearity of the lift. -/
theorem remove (n : ℕ) :
    ∃ W : Row m →L[ℝ] ℝ, ‖W‖ ≤ η ∧
      ∀ x ∈ band m (exceptional s.A), W x = ν P (s.t n) x := by
  obtain ⟨W,hW,hn⟩ := exists_extension_norm_eq (band m (exceptional s.A))
    (restricted P (s.t n) (exceptional s.A))
  exact ⟨W,hn.le.trans (s.cheap n).le,fun x hx => hW ⟨x,hx⟩⟩

def rowForm (n : ℕ) (W : Row m →L[ℝ] ℝ)
    (hW : ∀ x ∈ band m (exceptional s.A), W x = ν P (s.t n) x) :
    Bin.X →L[ℝ] ℝ :=
  let f := ν P (s.t n) - W
  let L : Bin.X →ₗ[ℝ] ℝ :=
    { toFun := fun b => f (s.lift b)
      map_add' := by
        intro b c
        have h := hW _ (s.add_mem b c)
        rw [map_sub,map_sub,map_add,map_add] at h
        simp only [f,sub_apply]
        linarith
      map_smul' := by
        intro c b
        have h := hW _ (s.smul_mem b c)
        rw [map_sub,map_sub,map_smul,map_smul] at h
        simp only [f,sub_apply,RingHom.id_apply,smul_eq_mul] at h ⊢
        linarith }
  L.mkContinuous (‖f‖ * 2) fun b => by
    refine (f.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.lift_bound b) (norm_nonneg f)

include s in
theorem lower : ((m : ℝ)+1) / 100 ≤ ‖P‖ := by
  by_contra! h
  have hc : 6 * ‖P‖ / ((m:ℝ)+1) < 6/100 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  choose W hw hh using s.remove
  let ψ := fun n => s.rowForm n (W n) (hh n)
  have he (n : ℕ) (b : Bin.X) :
      ψ n b = ν P (s.t n) (s.lift b) - W n (s.lift b) := rfl
  have hw' (n) (b : Bin.X) (hb : ‖b‖ ≤ 1) : |W n (s.lift b)| ≤ η * 2 := by
    rw [← Real.norm_eq_abs]
    exact ((W n).le_opNorm _).trans (mul_le_mul (hw n)
      ((s.lift_bound b).trans (by linarith)) (norm_nonneg _) η_pos.le)
  apply Bin.phillips ψ (δ := 1/10) (d := 1/2) (by norm_num) (by norm_num)
  · intro b hb
    have hu := (ν_null P s.ht (s.lift b)).abs
    rw [abs_zero] at hu
    filter_upwards [hu.eventually_lt_const (show (0:ℝ) < 1/20 by norm_num)] with n hn
    rw [he]
    refine (abs_sub ..).trans ?_
    have hw'' := hw' n b hb
    unfold η at hw''
    linarith
  · intro n
    have hd := s.difference n
    rw [changed,map_sub] at hd
    have hw'' := hw' n (Bin.e n) (Bin.χ_bound _)
    have h1 := abs_sub_le (ν P (s.t n) (test m s.hb (s.A n)))
      (ν P (s.t n) (s.lift (Bin.e n))) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h1
    have h2 := abs_sub_le (ν P (s.t n) (s.lift (Bin.e n))) (W n (s.lift (Bin.e n))) 0
    rw [sub_zero,sub_zero] at h2
    rw [he]
    unfold η at hd hw''
    linarith [s.big n]

end Probe.Packet

open Probe
theorem obstruction {m : ℕ} (P : Row m →L[ℝ] Row 0) (hp : Diagonal P) :
    ((m : ℝ)+1) / 100 ≤ ‖P‖ := by
  obtain ⟨b,W,R,G,hb,_,hl,hc,hs⟩ :=
    colored (fun a => (point (some a)).val) offCode base.val off_ne block blocks
      Prod.snd (ρ P) (2 * ‖P‖) (by positivity) (ρ_zero P) (ρ_nn P) (ρ_bound P)
      (ρ_add P) (exhaust P) (Legal P) (legal hp) η η_pos
  obtain ⟨s⟩ := choose_tests b W R G hb hl hc hs
  obtain ⟨p⟩ := packet s
  exact p.lower

end BL.CM
