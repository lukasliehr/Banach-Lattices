import Lean_Code.Free.Evaluation.Finite

/-! # The real scalar evaluations separate the completed free lattice -/

noncomputable section
namespace BL.F1
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every lattice term has a finite list of subterms whose absolute values
must commute with a functional to make it an evaluation on this term. -/
theorem Term.resolvers (a : Term E) :
    ∃ l : List (Free.{u,u} E), ∀ g : Free.{u,u} E →L[ℝ] ℝ,
      (∀ w ∈ l, g |w| = |g w|) →
      g (a.eval (delta E)) = evalAt (g.comp (delta E).toContinuousLinearMap) (a.eval (delta E)) := by
  induction a with
  | gen x =>
    refine ⟨[], fun g _ => ?_⟩
    simp [eval]
  | zero =>
    exact ⟨[], fun g _ => by simp [eval]⟩
  | add a b ha hb =>
    obtain ⟨l,hl⟩ := ha
    obtain ⟨r,hr⟩ := hb
    refine ⟨l ++ r, fun g hg => ?_⟩
    rw [eval, map_add, map_add, hl g (fun w h => hg w (List.mem_append_left _ h)),
      hr g (fun w h => hg w (List.mem_append_right _ h))]
  | scale c a ha =>
    obtain ⟨l,hl⟩ := ha
    refine ⟨l, fun g hg => ?_⟩
    rw [eval, map_smul, map_smul, hl g hg]
  | modulus a ha =>
    obtain ⟨l,hl⟩ := ha
    refine ⟨a.eval (delta E) :: l, fun g hg => ?_⟩
    rw [eval, hg _ (List.mem_cons_self ..), evalAt_abs,
      hl g (fun w h => hg w (List.mem_cons_of_mem _ h))]

theorem term_evaluation_estimate (z : Free.{u,u} E)
    (hz : ∀ f : E →L[ℝ] ℝ, evalAt f z = 0)
    (g : Free.{u,u} E →L[ℝ] ℝ) (hg : Monotone g) (a : Term E) :
    g (a.eval (delta E)) ≤ ‖g‖ * ‖a.eval (delta E) - z‖ := by
  obtain ⟨l,hl⟩ := a.resolvers
  obtain ⟨ι, _, G, hm, he, hs⟩ := splitPositive g hg l
  let f (i : ι) := (G i).comp (delta E).toContinuousLinearMap
  have hf (x : E) : ∑ i, |f i x| ≤ ‖g‖ * ‖x‖ := by
    calc
      _ ≤ ∑ i, G i |delta E x| := Finset.sum_le_sum fun i _ =>
        abs_f_le _ (hm i) _
      _ = g |delta E x| := he _
      _ ≤ _ := by
        apply le_trans (le_abs_self _)
        simpa only [Real.norm_eq_abs, norm_abs_eq_norm, LinearIsometry.norm_map] using
          g.le_opNorm |delta E x|
  refine le_trans ?_ (finite_evaluation f _ (norm_nonneg g) hf (a.eval (delta E) - z))
  rw [← he]
  exact Finset.sum_le_sum fun i _ => by
    rw [map_sub, hz, sub_zero, hl (G i) (hs i)]
    exact le_abs_self _

theorem evalAt_separates (z : Free.{u,u} E)
    (h : ∀ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 → evalAt f z = 0) : z = 0 := by
  have hz (f : E →L[ℝ] ℝ) : evalAt f z = 0 := by
    have hu := h (‖f‖⁻¹ • f) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg f)]
      exact inv_mul_le_one)
    rw [evalAt_scale f (by positivity), smul_apply, smul_eq_mul] at hu
    by_cases hf : f = 0
    · exact h f (by simp [hf])
    exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hf))
  have hd : Dense (Set.range (Term.eval (delta.{u,u} E))) := by
    have htop : (Term.values (delta.{u,u} E)).topologicalClosure = ⊤ := by
      exact generated _ (Submodule.isClosed_topologicalClosure _)
        (fun x => Submodule.le_topologicalClosure _ (show delta E x ∈
          Term.values (delta.{u,u} E) from ⟨.gen x, rfl⟩))
        (fun _ hw => Term.closure_abs _ hw)
    intro x
    change x ∈ (Term.values (delta.{u,u} E)).topologicalClosure
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ z
  have hfn : f z = ‖z‖ := by simpa using hf
  obtain ⟨g,hg⟩ := Upgrade.majorant f
  have hmono : Monotone g := by
    intro x y he
    have h₀ := hg (y-x) 0 (by rw [abs_zero]; exact sub_nonneg.mpr he)
    simpa using h₀
  have hbound : Set.range (Term.eval (delta.{u,u} E)) ⊆
      {w | g w ≤ ‖g‖ * ‖w - |z|‖} := by
    rintro _ ⟨a,rfl⟩
    exact term_evaluation_estimate |z| (by intro l; rw [evalAt_abs, hz, abs_zero]) g hmono a
  have hu : g |z| ≤ ‖g‖ * ‖|z| - |z|‖ := closure_minimal hbound
    (isClosed_le g.continuous (continuous_const.mul (continuous_id.sub continuous_const).norm))
    (hd |z|)
  rw [sub_self, norm_zero, mul_zero] at hu
  exact norm_le_zero_iff.mp (by rw [← hfn]; exact (le_abs_self _).trans ((hg _ _ le_rfl).trans hu))

end BL.F1
