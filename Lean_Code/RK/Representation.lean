import Lean_Code.RK.Matrix

/-! # The matrix of a positive operator

First extend the restriction to lifted finite-coordinate inputs. Precomposition
with the increment map gives the ambient matrix. Its positivity follows on
singletons by the shell limit, and hence everywhere by dominated convergence.
-/

open Filter Topology Set Finset
noncomputable section
namespace BL.RK

open Y

variable {C D I J : Type}

namespace Mat

theorem extend_raw (R : ↥(raw C) →L[ℝ] Y D) (hp : ∀ x, 0 ≤ x → 0 ≤ R x) :
    ∃ S : Mat C D, ∀ x : ↥(raw C), S.op x.val = R x := by
  let a (p : Vertex C) : ↥(raw C) := ⟨atom p,atom_raw _⟩
  let h (p : Vertex C) := R (a p)
  have hn : ∀ p, 0 ≤ h p := fun p => hp _ (atom_nonneg p)
  have hb : Col.Bdd h ‖R‖ := by
    intro x s
    let y := ∑ p ∈ s, x p • a p
    have he : (∑ p ∈ s, x p • h p) = R y := by simp [y,h,map_sum]
    have hy : y.val = mask s x := by
      rw [mask_finset]
      simp [y, a]
    rw [he]
    apply (R.le_opNorm y).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg R)
    change ‖y.val‖ ≤ ‖x‖
    rw [hy]
    exact mask_norm _ _
  let M := Col.matrix h ‖R‖ hn hb
  refine ⟨M,fun x => ?_⟩
  have he (s : Finset (Vertex C)) :
      M.op (mask s x.val) = R ⟨mask s x.val,mask_raw _ s.finite_toSet⟩ := by
    let y := ∑ p ∈ s, x.val p • a p
    have hy : (⟨mask s x.val,mask_raw _ s.finite_toSet⟩ : ↥(raw C)) = y := by
      apply Subtype.ext
      change mask s x.val = y.val
      rw [mask_finset]
      simp [y,a]
    rw [hy,mask_finset,map_sum]
    simp [y,map_sum,map_smul,M,Col.matrix_atom,h]
  have ht := mask_tendsto x.property
  have ht' : Tendsto (fun s : Finset (Vertex C) =>
      (⟨mask s x.val,mask_raw _ s.finite_toSet⟩ : ↥(raw C))) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr ht
  exact tendsto_nhds_unique ((M.op.continuous.tendsto _).comp ht)
    (((R.continuous.tendsto _).comp ht').congr (fun s => (he s).symm))

end Mat

namespace Family

variable (A : Family C I) (B : Family D J)

def incLift : ↥(raw C) →L[ℝ] A.X :=
  (lift.toContinuousLinearMap.comp (raw C).subtypeL).codRestrict A.space
    fun x => A.U_space (lift_mem_U x.property)

theorem shiftExtension (T : A.X →L[ℝ] B.X) (hp : ∀ x, 0 ≤ x → 0 ≤ T x) :
    ∃ S : Y C →L[ℝ] Y D, Normal S ∧ ∀ x : A.X, x.val ∈ U C → S x.val = (T x).val := by
  let R := (B.space.subtypeL.comp T).comp A.incLift
  have hr : ∀ x, 0 ≤ x → 0 ≤ R x := fun x hx => hp _ (lift_pos (show 0 ≤ x.val from hx))
  obtain ⟨M,hM⟩ := Mat.extend_raw R hr
  refine ⟨M.op.comp delta.toContinuousLinearMap,
    Y.Normal.deltaComp M.normal,fun x hx => ?_⟩
  let z : ↥(raw C) := ⟨delta x.val,hx⟩
  have he : A.incLift z = x := Subtype.ext (lift_delta x.val)
  change M.op z.val = (T x).val
  rw [hM]
  change (T (A.incLift z)).val = _
  rw [he]

theorem shell_normal (S : Y C →L[ℝ] Y D) (hs : Normal S) (p : Vertex C) (q : Vertex D) :
    Tendsto (fun n => S (shell p n) q) atTop (𝓝 (S (atom p) q)) :=
  hs (shell p) (atom p) (shell p 0) (fun n => by
    rw [abs_of_nonneg (shell_pos _ _)]; exact shell_le p n) (shell_limit p) q

theorem mat_pos (T : A.X →L[ℝ] B.X) (hp : ∀ x, 0 ≤ x → 0 ≤ T x) :
    ∃ M : Mat C D, ∀ x : A.X, x.val ∈ U C → M.op x.val = (T x).val := by
  obtain ⟨S,hs,he⟩ := A.shiftExtension B T hp
  have hpos (p : Vertex C) : 0 ≤ S (atom p) := by
    rw [Y.nonneg]
    intro q
    apply ge_of_tendsto (shell_normal S hs p q)
    refine Eventually.of_forall fun n => ?_
    let u : A.X := ⟨shell p n,A.U_space (shell_U _ _)⟩
    change 0 ≤ S u.val q
    rw [he u (shell_U _ _)]
    exact Y.nonneg.mp (show 0 ≤ (T u).val from hp u (shell_pos _ _)) q
  exact ⟨⟨S,fun {_} => Y.Normal.pos hs hpos,hs⟩,he⟩

structure Acts (T : A.X →L[ℝ] B.X) (M : Mat C D) : Prop where
  pos : ∀ x, 0 ≤ x → 0 ≤ T x
  agree : ∀ x : A.X, x.val ∈ U C → M.op x.val = (T x).val
  lower : ∀ x : A.X, 0 ≤ x → M.op x.val ≤ (T x).val

theorem matrix (T : A.X →L[ℝ] B.X) (hp : ∀ x, 0 ≤ x → 0 ≤ T x) :
    ∃ M : Mat C D, A.Acts B T M := by
  obtain ⟨M,he⟩ := A.mat_pos B T hp
  refine ⟨M,hp,he,fun x hx => ?_⟩
  rw [Y.le_def]
  intro q
  apply le_of_tendsto (Y.Normal.finite M.normal x.val q)
  refine Eventually.of_forall fun s => ?_
  have h₀ : 0 ≤ x.val := hx
  let z := mask (s : Set (Vertex C)) x.val
  have hz : 0 ≤ z := mask_nonneg _ h₀
  have hz' := lift_mem_U (mask_raw x.val s.finite_toSet)
  let u : A.X := x ⊓ (⟨lift z,A.U_space hz'⟩ : A.X)
  have hu : u.val ∈ U C := by
    have hu₀ : 0 ≤ u.val := le_inf h₀ (lift_pos hz)
    apply (A.good u.property).ideal hz'
    rw [abs_of_nonneg hu₀,abs_of_nonneg (lift_pos hz)]
    exact inf_le_right
  have hu' : z ≤ u.val := le_inf (mask_le _ h₀) (le_lift hz)
  have hm := M.mono hu'
  rw [he u hu] at hm
  have ht := hp _ (sub_nonneg.mpr (show u ≤ x from inf_le_left))
  rw [map_sub,sub_nonneg] at ht
  exact Y.le_def.mp (hm.trans ht) q

end Family
end BL.RK
