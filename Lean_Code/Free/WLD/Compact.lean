import Lean_Code.Free.WLD.Chain

/-! # Countable support on projection increments from weak compactness -/

open Set
open scoped Pointwise
noncomputable section

namespace BL.F8.Support

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Submodule ℝ X} {K : Set X} {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    {A : ι → Set X} {T : Finset X → Set (Dual X)}

private theorem compact_diff (h : IsCompact (weak X '' K)) :
    IsCompact (weak X '' (K - K)) := by
  have he : weak X '' (K - K) =
      (fun p : WeakSpace ℝ X × WeakSpace ℝ X => p.1 - p.2) ''
        ((weak X '' K) ×ˢ (weak X '' K)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x,hx,y,hy,rfl⟩, rfl⟩
      exact ⟨(weak X x, weak X y), ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩, rfl⟩
    · rintro ⟨⟨_,_⟩, ⟨⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  rw [he]
  exact (h.prod h).image (continuous_fst.sub continuous_snd)

/-- Uniformly large differences cannot occur on infinitely many increments.
An increasing sequence of them would have a weak cluster point supported
on its union of stages and annihilated by all preceding tests. -/
theorem large_finite (hm : Monotone A) (hK : IsCompact (weak X '' K))
    (hs : ∀ i, Stage Z K (A i) (mark T (A i)))
    (f : Dual X) {ε : ℝ} (hε : 0 < ε) :
    {i | ∃ z ∈ jump T A i, z ∈ K - K ∧ ε ≤ |f z|}.Finite := by
  classical
  let S := {i | ∃ z ∈ jump T A i, z ∈ K - K ∧ ε ≤ |f z|}
  by_contra hinf
  let _ : Infinite S := Set.Infinite.to_subtype hinf
  obtain ⟨p,hp⟩ := Infinite.exists_strictMono_or_strictAnti S
  let j (n : ℕ) := (p n).val
  have hj : StrictMono j := fun _ _ h => hp.resolve_right (not_strictAnti_of_wellFoundedLT p) h
  let D := through A (range j)
  let B := weak X '' ((K - K) ∩ (Hull D : Set X)) ∩
    {z : WeakSpace ℝ X | ε ≤ |f ((weak X).symm z)|}
  have hB : IsCompact B :=
    (compact_part (compact_diff hK) D).inter_right
      (isClosed_le continuous_const (weak_eval f).abs)
  let E (n : ℕ) := weak X '' (ann (mark T (A (j n))) : Set X)
  have he (n : ℕ) : IsClosed (E n) := weak_closed (closed_ann _)
  have hfinite (s : Finset ℕ) : (B ∩ ⋂ n ∈ s, E n).Nonempty := by
    obtain ⟨m, hm'⟩ := s.exists_nat_subset_range
    obtain ⟨z, ⟨hza,hzf⟩, hzk, hz⟩ := (p m).property
    have hzd : z ∈ Hull D := mono (subset_through (A := A) (mem_range_self m)) hza
    refine ⟨weak X z, ⟨⟨z, ⟨hzk, hzd⟩, rfl⟩, hz⟩, mem_iInter₂.mpr ?_⟩
    intro n hn
    have hnm : j n < j m := hj (Finset.mem_range.mp (hm' hn))
    have hsub : A (j n) ⊆ through A (Iio (j m)) := subset_through hnm
    exact ⟨z, mem_ann.mpr (fun l hl => mem_ann.mp hzf l (mark_mono hsub hl)), rfl⟩
  obtain ⟨_, ⟨⟨z, ⟨_, hzd⟩, rfl⟩, hz⟩, hez⟩ := hB.inter_iInter_nonempty E he hfinite
  have h0 : z ∈ (⊥ : Submodule ℝ X) := by
    refine through_limit hm (fun i => (hs i).norms) (by simp) hzd ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨v,hv,hv'⟩ := mem_iInter.mp hez n
    have hvz : v = z := (weak X).injective hv'
    subst v
    exact ⟨0, (Hull _).zero_mem, Submodule.zero_mem _,
      fun l hl => (map_zero l).trans (mem_ann.mp hv l hl).symm⟩
  have hz' : ε ≤ |f z| := hz
  rw [Submodule.mem_bot] at h0
  rw [h0, map_zero, abs_zero] at hz'
  exact hε.not_ge hz'

variable [CompleteSpace X]

theorem compact_jumps (hm : Monotone A) (hk : ∀ i, A i ⊆ K) (hK : IsCompact (weak X '' K))
    (hs : ∀ i, Stage Z K (A i) (mark T (A i)))
    (hp : ∀ i, Stage Z K (through A (Iio i)) (prior T A i)) (f : Dual X) :
    {i | ∃ z ∈ jump T A i, f z ≠ 0}.Countable := by
  let L (n : ℕ) := {i | ∃ z ∈ jump T A i, z ∈ K - K ∧ 1 / ((n : ℝ) + 1) ≤ |f z|}
  have hc : (⋃ n, L n).Countable := countable_iUnion fun n =>
    (large_finite hm hK hs f (by positivity : 0 < 1 / ((n : ℝ) + 1))).countable
  apply hc.mono
  intro i hi
  obtain ⟨x, hx, hd⟩ := detect (hp i) f hi
  obtain ⟨y, hyk, hy, he⟩ := (hp i).get x (hk i hx)
  have hn : f (x - y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (hd y hy he).symm
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (abs_pos.mpr hn)
  refine mem_iUnion.mpr ⟨n, x - y, ⟨?_, ?_⟩, ⟨x, hk i hx, y, hyk, rfl⟩, hn'.le⟩
  · exact (Hull _).sub_mem (incl hx) (mono (before_le hm i) hy)
  · exact mem_ann.mpr fun l hl => by rw [map_sub, he l hl, sub_self]

end BL.F8.Support
