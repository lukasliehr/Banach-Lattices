import Lean_Code.Preduals.Selection.Thinning

/-!
# Three uniform failures on a colored array

A maximal compatible set has full cardinality. Thin it by the parameters
of the witness, its failure type and its value in the coordinate space.
For a failure away from the original coordinate the target map then
either has an infinite fiber or admits a full-size injective restriction.
-/

open Cardinal Set
open scoped Classical
noncomputable section

namespace BL.A3
namespace Selection

variable {D : Coordinate} {K : Type} {c : Coloring D K}

private abbrev Parameters (D : Coordinate) :=
  Bool × D.H × ℝ × ℝ × (D.E ⊕ D.E)

private theorem few_parameters (hr : (#K).IsRegular)
    (hE : #D.E < #K) (hH : #D.H < #K) (hℝ : #ℝ < #K) :
    #(Parameters D) < #K := by
  have hb : #Bool < #K := (lt_aleph0_of_finite _).trans_le hr.aleph0_le
  simp only [Parameters,mk_prod,mk_sum,lift_id]
  exact mul_lt_of_lt hr.aleph0_le hb (mul_lt_of_lt hr.aleph0_le hH
    (mul_lt_of_lt hr.aleph0_le hℝ (mul_lt_of_lt hr.aleph0_le hℝ
      (add_lt_of_lt hr.aleph0_le hE hE))))

private def Failed (Z : Family c) (C : ℝ) (i : K) : Parameters D → Prop
  | (e,h,M,a,Sum.inl v) =>
    0 ≤ M ∧ 0 ≤ a ∧ v ≠ 0 ∧
      ∃ (x : Arrays c) (j : K), i ≠ j ∧ x ∈ Z i e h M a ∧ x.val j = v
  | (e,h,M,a,Sum.inr v) =>
    0 ≤ M ∧ 0 ≤ a ∧ C * a < D.p h v ∧
      ∃ x ∈ Z i e h M a, x.val i = v ∧ ∀ j, i ≠ j → x.val j = 0

private theorem witness {Z : Family c} {C : ℝ} (hf : ¬∃ i, Good Z C i) (i : K) :
    ∃ p, Failed Z C i p := by
  by_contra hn
  refine hf ⟨i,?_⟩
  intro e h M a hM ha x hx
  have hs : ∀ j, i ≠ j → x.val j = 0 := by
    intro j hij
    by_contra hv
    exact hn ⟨(e,h,M,a,Sum.inl (x.val j)),hM,ha,hv,x,j,hij,hx,rfl⟩
  refine ⟨hs,le_of_not_gt fun hlt => ?_⟩
  exact hn ⟨(e,h,M,a,Sum.inr (x.val i)),hM,ha,hlt,x,hx,rfl,hs⟩

private theorem uniform_failure (hc : StrongColoring c) (hr : (#K).IsRegular)
    {R : K → K → Prop} {Z : Family c} {C : ℝ}
    {T : Set K} (hT : #K ≤ #T) (hp : T.Pairwise R)
    (p : Parameters D) (hw : ∀ i ∈ T, Failed Z C i p) :
    Failure Z R C := by
  have hpos : 0 < #T := (aleph0_pos.trans_le hr.aleph0_le).trans_le hT
  obtain ⟨i₀,hi₀⟩ := Cardinal.mk_set_ne_zero_iff.mp hpos.ne'
  let _ : Nonempty K := ⟨i₀⟩
  rcases p with ⟨e,h,M,a,v|v⟩
  · obtain ⟨hM,ha,hv,_⟩ := hw i₀ hi₀
    choose! x t hne hz he using fun i hi => (hw i hi).2.2.2
    refine ⟨e,h,M,a,hM,ha,?_⟩
    rcases thin_targets hr hT t with ⟨j,hj⟩ | ⟨U,hu,hcard,hinj⟩
    · refine Or.inl ⟨v,j,hv,?_⟩
      intro n
      obtain ⟨s,hs,hsn⟩ := hj.exists_subset_card_eq n
      refine ⟨s,x,hsn,hp.mono (fun _ hi => (hs hi).1),?_⟩
      intro i hi
      obtain ⟨hit,ht⟩ := hs hi
      exact ⟨hz i hit,ht ▸ he i hit⟩
    · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
      intro n
      obtain ⟨s,hs,hsn,hc₁,hc₂⟩ := pair_cliques hc hcard hinj
        (fun i hi => hne i (hu hi)) n
      have hst := hs.trans hu
      exact ⟨s,x,t,hsn,hp.mono hst,hinj.mono hs,hc₁,hc₂,
        fun i hi => ⟨hz i (hst hi),he i (hst hi)⟩⟩
  · obtain ⟨hM,ha,hv,_⟩ := hw i₀ hi₀
    choose! x hz he hs using fun i hi => (hw i hi).2.2.2
    refine ⟨e,h,M,a,hM,ha,Or.inr (Or.inr ⟨v,hv,?_⟩)⟩
    intro n
    obtain ⟨s,hsub,hcard,hcl⟩ := hc.clique T hT (some h) n
    exact ⟨s,x,hcard,hp.mono hsub,hcl,fun i hi =>
      ⟨hz i (hsub hi),he i (hsub hi),hs i (hsub hi)⟩⟩

end Selection

open Selection

/-- Uniform witnesses for failure of the coordinate conclusion. -/
theorem selection {D : Coordinate} {K : Type} {c : Coloring D K}
    (hc : StrongColoring c) (hr : (#K).IsRegular)
    (hE : #D.E < #K) (hH : #D.H < #K) (hℝ : #ℝ < #K)
    (R : K → K → Prop) (hs : ∀ i j, R i j → R j i)
    (hsmall : ∀ i, ∃ f : D.E → Set K, (∀ x, (f x).Countable) ∧
      ∀ j, ¬ R i j → ∃ x, j ∈ f x)
    (Z : Family c) (C : ℝ) (hf : ¬∃ i, Good Z C i) :
    Failure Z R C := by
  have hu : ℵ₀ < #K := Cardinal.aleph0_lt_continuum.trans
    ((Cardinal.mk_real).symm.trans_lt hℝ)
  have hbad (i : K) : #{j | ¬ R i j} < #K := by
    obtain ⟨f,hcount,hsub⟩ := hsmall i
    have hu' : #(⋃ x, f x) < #K :=
      (card_iUnion_lt_iff_forall_of_isRegular hr hE).mpr
        (fun x => (le_aleph0_iff_set_countable.mpr (hcount x)).trans_lt hu)
    exact (mk_le_mk_of_subset (fun j hj => mem_iUnion.mpr (hsub j hj))).trans_lt hu'
  obtain ⟨S,hS,hpair⟩ := thin_sources hr R hs hbad
  choose p hp using Selection.witness hf
  obtain ⟨q,T,hsub,hcard,he⟩ := infinite_pigeonhole_set (fun i : S => p i.val)
    (#K) hS hr.aleph0_le ((Selection.few_parameters hr hE hH hℝ).trans_eq hr.cof_ord.symm)
  refine Selection.uniform_failure hc hr hcard (hpair.mono hsub) q ?_
  intro i hi
  exact (show p i = q from he hi) ▸ hp i

end BL.A3
