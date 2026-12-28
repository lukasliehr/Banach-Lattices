import Lean_Code.Free.Truncation
import Lean_Code.Free.Tree.Branches
import Lean_Code.Free.Upgrade.Compact

/-! # Weakly null positive families generating the lattice of any block image -/

open Filter Topology
noncomputable section

namespace BL.F1
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Uniformly bounded signed sums rule out a functional being uniformly
large on vectors dominated by the associated moduli. -/
theorem weakNullOfSignedSums (v y : ℕ → X) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ (s : Finset ℕ) (e : ℕ → ℝ), (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C)
    (hy : ∀ i, |y i| ≤ |v i|) (f : X →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, |f (y i)| < ε := by
  by_contra! h
  obtain ⟨g, hg⟩ := Upgrade.majorant f
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C * ‖g‖ / ε)
  have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let s := Finset.range (m ^ 2)
  obtain ⟨w, _, hw, hs⟩ := Q7.signs v C hv (m ^ 2)
  have hsum : |(∑ i ∈ s, |v i|)| ≤ (m : ℝ) • w := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have h' := hs s (Finset.Subset.refl _)
    simpa only [s, Finset.card_range, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] using h'
  have hn := norm_le_norm_of_abs_le_abs (hsum.trans (le_abs_self _))
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  have hc : (m : ℝ)^2 * ε ≤ ‖g‖ * (m * (2 * C)) := by
    calc
      _ = ∑ _i ∈ s, ε := by simp [s]
      _ ≤ ∑ i ∈ s, g |v i| := Finset.sum_le_sum fun i _ => (h i).trans (hg _ _ (hy i))
      _ = g (∑ i ∈ s, |v i|) := (map_sum _ _ _).symm
      _ ≤ ‖g‖ * ‖∑ i ∈ s, |v i|‖ := by
        apply le_trans (le_abs_self _)
        rw [← Real.norm_eq_abs]
        exact g.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn.trans
        (mul_le_mul_of_nonneg_left hw hmpos.le)) (norm_nonneg _)
  nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hm) hmpos]

namespace Tree

omit [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem signed_image (T : E →L[ℝ] X) (g : ℕ → Branch) (v : Block)
    (hs : Signed g v) (s : Finset ℕ) (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
    ‖∑ i ∈ s, e i • T (J (g i) v)‖ ≤ ‖T‖ * (2 * ‖v‖) := by
  simpa only [map_sum, map_smul] using T.le_opNorm_of_le (hs s e he)

theorem family_offFinite (T : E →L[ℝ] X) (t : Tag) : OffFinite (family T t) := by
  intro f ε hε
  let S := {γ : Branch | same t γ ∧ ε ≤ |f (gen T t γ)|}
  suffices hs : S.Finite by
    refine (hs.image (gen T t)).subset ?_
    rintro x ⟨⟨γ,hγ,rfl⟩, hx⟩
    exact ⟨γ, ⟨hγ, hx⟩, rfl⟩
  by_contra hinf
  obtain ⟨g, _, hgs, hg⟩ := branchSelection (2 * (t.2.1 + t.1)) S hinf (by
    intro γ hγ η hη i hi
    exact (hγ.1 ⟨i,hi⟩).trans (hη.1 ⟨i,hi⟩).symm)
  obtain ⟨v,hv,hd⟩ : ∃ v, Signed g v ∧
      (v = axis t.1 t.2.2.1 ∨ v = axis t.1 t.2.2.1 - tail t.2.1 ∨
        v = axis t.1 t.2.2.1 + tail t.2.1) := by
    rcases hg with h | ⟨k,hk,h⟩
    · exact ⟨_, h _, Or.inl rfl⟩
    rcases kernel_choice t.2.1 t.1 k hk t.2.2.1 with h₁ | h₂ | h₃
    · exact ⟨_, h _ h₁, Or.inl rfl⟩
    · exact ⟨_, h _ h₂, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h _ h₃, Or.inr (Or.inr rfl)⟩
  obtain ⟨i, hi⟩ := weakNullOfSignedSums (fun i => T (J (g i) v))
    (fun i => gen T t (g i)) (‖T‖ * (2 * ‖v‖)) (by positivity)
    (signed_image T g v hv) (fun i => gen_dom T t (g i) v hd) f hε
  exact hi.not_ge (hgs i).2

end Tree
end BL.F1

