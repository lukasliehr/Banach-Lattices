import Lean_Code.FX.Average
import Lean_Code.FX.Signals

/-! # The integer lower bound

A vertex is coloured by the entire diagonal map of the proposed retraction.
The labelling lemma then fixes one finite tuple of maps for *all* changes of
variables. Disjoint small indicators have bounded finite sums, so their
complements force the norm of the retraction up to the number of vertices
in a row.
-/

open Filter Topology BL.Q8
noncomputable section
namespace BL.FX

abbrev Colour := Bidual X →L[ℝ] X

private theorem complementary_bound {I : Type} [Fintype I] (T : I → Colour) (C : ℝ)
    (ht : ∀ j, Retr (T j)) (hn : ∀ j, ‖T j‖ ≤ C)
    (h : ∀ i, ‖∑ j, T j (bigZ i)‖ ≤ C) :
    (Fintype.card I : ℝ) ≤ C := by
  let k := (Fintype.card I : ℝ)
  have he (m : ℕ) : (m : ℝ) * k ≤ m * C + k * C := by
    let B := ∑ i ∈ Finset.range m, ∑ j, T j (bigZ i)
    let S := ∑ j, T j (∑ i ∈ Finset.range m, smallZ i)
    have hB : ‖B‖ ≤ m * C := by
      unfold B
      refine (norm_sum_le ..).trans ?_
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range m) (fun i _ => h i)
    have hS : ‖S‖ ≤ k * C := by
      unfold S
      refine (norm_sum_le ..).trans ?_
      have hs (j) := ((T j).le_opNorm (∑ i ∈ Finset.range m, smallZ i)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (sum_smallZ _)).trans (hn j))
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)
    have hu : B + S = (m : ℝ) • k • X.unit := by
      unfold B S k
      simp only [bigZ,map_sub,map_sum,Finset.sum_sub_distrib,ht _ X.unit]
      rw [Finset.sum_comm (s := Finset.range m) (t := Finset.univ)
        (f := fun i j => T j (smallZ i)),sub_add_cancel]
      simp only [Finset.sum_const,Finset.card_univ,Finset.card_range,Nat.cast_smul_eq_nsmul]
    have hbs := (norm_add_le B S).trans (add_le_add hB hS)
    rw [hu,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (show 0 ≤ k from Nat.cast_nonneg _),
      X.norm_unit,mul_one] at hbs
    exact hbs
  change k ≤ C
  by_contra! hlt
  obtain ⟨m,hm⟩ := exists_nat_gt (k*C/(k-C))
  have hg := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm
  nlinarith [he m]

namespace Rows

variable {I : Type} [Fintype I] [Nonempty I] {R : Rows I}

open Space

def Universal (R : Rows I) (ρ : I ↪ ℕ) : Prop :=
  ∀ c : R.G.V → Colour, ∃ d : I → Colour, ∀ i n : ℕ, ∃ a : R.G.E,
    (∀ j, c (R.G.atV a j) = d j) ∧ (∀ j, R.act a j = tail n (swap i (ρ j)))

theorem lower (ρ : I ↪ ℕ) (hu : R.Universal ρ) (P : Bidual R.Space →L[ℝ] R.Space)
    (hp : Retr P) : (Fintype.card I : ℝ) ≤ ‖P‖ := by
  obtain ⟨d,hd⟩ := hu (part P)
  obtain ⟨a₀,h₀,_⟩ := hd 0 0
  refine complementary_bound d ‖P‖ (fun j => ?_) (fun j => ?_) ?_
  · rw [← h₀ j]
    exact part_retr hp _
  · rw [← h₀ j]
    exact part_norm P _
  intro i
  apply remove_tail (fun j => d j (bigZ i)) (fun j => swap i (ρ j))
  intro n
  obtain ⟨a,hc,ha⟩ := hd i n
  have H (s : I → ℝ) (hs : ∀ j, |s j| = 1) :
      ‖∑ j, s j • second (ins R (R.G.atV a j)) (bigZ i)‖ ≤ 1 := by
    have hl := WLimit.sum Finset.univ (fun j =>
      ((big_limit i).map (ins R (R.G.atV a j))).smul (s j))
    apply hl.bound zero_le_one
    filter_upwards [eventually_gt_atTop n] with l hn
    refine signed_test (R := R) a s hs (fun _ => big i l) (fun _ => norm_big i l) ?_
    simp_rw [ha]
    exact sum_pull_big ρ i n l hn
  have h := Space.diagonal P a (fun _ => bigZ i) H
  simp_rw [ha,hc] at h
  exact h

end Rows

/-- A row space of width n which realizes every pair of tail parameters
on rows with a single common tuple of vertex colours. -/
theorem exists_rows (n : ℕ) (hn : 0 < n) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (R : Rows I),
      Fintype.card I = n ∧ ∀ P : Bidual R.Space →L[ℝ] R.Space, Retr P → (n : ℝ) ≤ ‖P‖ := by
  obtain ⟨I,_,G,hI,hG⟩ := Grid.exists_rich n Colour Unit (ℕ × ℕ)
  let : Nonempty I := Fintype.card_pos_iff.mp (by rwa [hI])
  let ρ : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  obtain ⟨tag,h⟩ := hG (fun _ => ())
  let R : Rows I := ⟨G,fun a j => tail (tag a).2 (swap (tag a).1 (ρ j))⟩
  have hu : R.Universal ρ := by
    intro c
    obtain ⟨_,d,hd⟩ := h c
    refine ⟨d,fun i m => ?_⟩
    obtain ⟨a,_,he,hc⟩ := hd (i,m)
    refine ⟨a,hc,fun j => ?_⟩
    change tail (tag a).2 (swap (tag a).1 (ρ j)) = _
    rw [he]
  refine ⟨I,inferInstance,inferInstance,R,hI,fun P hp => ?_⟩
  rw [← hI]
  exact Rows.lower ρ hu P hp

end BL.FX
