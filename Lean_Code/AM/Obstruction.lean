import Lean_Code.AM.Space.Dual
import Lean_Code.AM.Directions

/-! # The obstruction to being isomorphic to a space of continuous functions

The compact space in a proposed isomorphism need have no countability
properties. Each of the selected subsequences is read at a cluster point
using the same ultrafilter for all continuous functions on that subsequence.
-/

open Filter Topology
noncomputable section
namespace BL.Q5

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [T2Space K] in
theorem compactLimits (s : ℕ → K) :
    ∃ t : K, ∀ (f : C(K, ℝ)) (b : ℝ), Tendsto (fun n => f (s n)) atTop (𝓝 b) → f t = b := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨t, _, ht⟩ := isCompact_univ.ultrafilter_le_nhds (l.map s) (by simp)
  have he : Tendsto s (l : Filter ℕ) (𝓝 t) := ht
  exact ⟨t, fun f _ hf => tendsto_nhds_unique ((f.continuous.tendsto t).comp he)
    (hf.mono_left (Ultrafilter.of_le _))⟩

theorem equiv_bound {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : Y ≃L[ℝ] Z) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖A x‖ ≤ M * ‖x‖ :=
  A.toContinuousLinearMap.bound

omit [T2Space K] in
/-- An isomorphism forces the images of the coordinate vectors to
have evaluations bounded uniformly away from zero. -/
theorem diagonal_points (P : System) (v : S → V) (T : X P v ≃L[ℝ] C(K, ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t : ℕ → K, ∀ n, δ ≤ |T (unit P v n 0) (t n)| := by
  obtain ⟨M, hp, hbound⟩ := equiv_bound (Y := C(K, ℝ)) (Z := X P v) T.symm
  have hh (n : ℕ) : 1 ≤ M * ‖T (unit P v n 0)‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply, norm_unit] using hbound (T (unit P v n 0))
  have he (n : ℕ) : ∃ t, (1/2) / M ≤ |T (unit P v n 0) t| := by
    by_contra! h
    have hn : ‖T (unit P v n 0)‖ ≤ (1/2) / M := by
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x => by
        rw [Real.norm_eq_abs]; exact (h x).le
    linarith [(le_div_iff₀ hp).mp hn, hh n]
  choose t ht using he
  exact ⟨_, by positivity, t, ht⟩


/-- Three distinct evaluations cannot differ on just one generator of a
linearly dense family. The coefficients below annihilate both constants
and its three prescribed values. -/
theorem independence (P : System) (v : S → V) (T : X P v ≃L[ℝ] C(K, ℝ))
    (ξ : Branch) (p q r : K)
    (hu : ∀ n i, T (unit P v n i) p = T (unit P v n i) q ∧
      T (unit P v n i) p = T (unit P v n i) r)
    (ho : ∀ η, η ≠ ξ → T (pattern P v η) p = T (pattern P v η) q ∧
      T (pattern P v η) p = T (pattern P v η) r)
    (hpq : T (pattern P v ξ) p ≠ T (pattern P v ξ) q)
    (hpr : T (pattern P v ξ) p ≠ T (pattern P v ξ) r)
    (hqr : T (pattern P v ξ) q ≠ T (pattern P v ξ) r) : False := by
  let z := T (pattern P v ξ)
  let a := z q - z r
  let b := z r - z p
  let c := z p - z q
  let φ (x : K) := (ContinuousMap.evalCLM (M := ℝ) ℝ x).comp T.toContinuousLinearMap
  let L : X P v →L[ℝ] ℝ := a • φ p + b • φ q + c • φ r
  have he (x : X P v) : L x = a * T x p + b * T x q + c * T x r := rfl
  have hz (x : X P v) (hx : T x p = T x q ∧ T x p = T x r) : L x = 0 := by
    rw [he, ← hx.1, ← hx.2]
    unfold a b c
    ring
  have hl : L = 0 := by
    apply ContinuousLinearMap.ext_on (generator_dense P v)
    rintro x (⟨n,i,rfl⟩ | ⟨η,rfl⟩)
    · exact hz _ (hu n i)
    by_cases h : η = ξ
    · subst η
      change L (pattern P v ξ) = 0
      rw [he]
      unfold a b c z
      ring
    exact hz _ (ho η h)
  have hd : Disjoint ({q,r} : Set K) {p} := by
    simp [Set.disjoint_singleton_right]
    grind
  obtain ⟨f, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    (Set.toFinite {q,r}).isClosed isClosed_singleton hd
  have hp : f p = 1 := h1 (Set.mem_singleton p)
  have hq : f q = 0 := h0 (by simp)
  have hr : f r = 0 := h0 (by simp)
  have h := he (T.symm f)
  rw [hl, T.apply_symm_apply, hp, hq, hr] at h
  exact hqr (sub_eq_zero.mp (show a = 0 by simpa using h.symm))


omit [T2Space K] in
theorem evaluation_bound (P : System) (v : S → V) (T : X P v ≃L[ℝ] C(K, ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : K, ∀ x : X P v, |T x t| ≤ M * ‖x‖ := by
  obtain ⟨M, hp, hbound⟩ := equiv_bound (Y := X P v) (Z := C(K, ℝ)) T
  refine ⟨M, hp, fun t x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((T x).norm_coe_le_norm t).trans (hbound x)

/-- If all other generators have common limits while a single one takes
three distinct limiting values, three point evaluations would be linearly
dependent. Surjectivity onto the entire function space rules this out. -/
theorem incompatible_limits (P : System) (v : S → V) (T : X P v ≃L[ℝ] C(K, ℝ))
    (ξ : Branch) (w : S → ℕ → K) (z : V) (c : ℝ)
    (hu : ∀ l i, ∃ d : ℝ, ∀ b : S, Tendsto (fun n => T (unit P v l i) (w b n)) atTop (𝓝 d))
    (ho : ∀ η, η ≠ ξ → ∃ d : ℝ, ∀ b : S, Tendsto (fun n => T (pattern P v η) (w b n)) atTop (𝓝 d))
    (hx : ∀ b : S, Tendsto (fun n => T (pattern P v ξ) (w b n)) atTop (𝓝 (c + z ⬝ᵥ v b)))
    (hval : ∃ i j k, z ⬝ᵥ v i ≠ z ⬝ᵥ v j ∧ z ⬝ᵥ v i ≠ z ⬝ᵥ v k ∧ z ⬝ᵥ v j ≠ z ⬝ᵥ v k) :
    False := by
  choose t ht using fun b => compactLimits (w b)
  obtain ⟨i,j,k,hij,hik,hjk⟩ := hval
  have he (b) := ht b _ _ (hx b)
  apply independence P v T ξ (t i) (t j) (t k)
  · intro l a
    obtain ⟨d,h⟩ := hu l a
    exact ⟨(ht i _ _ (h i)).trans (ht j _ _ (h j)).symm,
      (ht i _ _ (h i)).trans (ht k _ _ (h k)).symm⟩
  · intro η hη
    obtain ⟨d,h⟩ := ho η hη
    exact ⟨(ht i _ _ (h i)).trans (ht j _ _ (h j)).symm,
      (ht i _ _ (h i)).trans (ht k _ _ (h k)).symm⟩
  · rw [he, he]; exact fun h => hij (add_left_cancel h)
  · rw [he, he]; exact fun h => hik (add_left_cancel h)
  · rw [he, he]; exact fun h => hjk (add_left_cancel h)


/-- The selected system rules out any continuous-function representation,
even when the proposed isomorphism ignores the lattice operations. -/
theorem no_continuous_model (P : System) (hp : Selects P v)
    (T : X P v ≃L[ℝ] C(K, ℝ)) : False := by
  obtain ⟨δ, hδ, t, ht⟩ := diagonal_points P v T
  obtain ⟨M, hM, hb⟩ := evaluation_bound P v T
  let φ (n : ℕ) : X P v →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM (M := ℝ) ℝ (t n)).comp T.toContinuousLinearMap
  choose a β ha hsum hβ hs hu hgen using
    (fun n => dual P v norm_v_le v_nonneg (φ n) M hM.le (hb (t n)))
  have hdiag (n : ℕ) : δ ≤ |a n n 0| := by
    rw [← hu]
    exact ht n
  obtain ⟨ξ, r, z, c, hz, _, h₁, h₂, h₃⟩ :=
    hp a β (3*M) δ ha hsum hβ hs hδ hdiag
  apply incompatible_limits P v T ξ (fun i n => t (r i n)) z c _ _ _ (three_values z hz)
  · intro l i
    obtain ⟨d,hd⟩ := h₁ _ (single_tendsto l i)
    refine ⟨d, fun b => (hd b).congr' (Eventually.of_forall fun n => ?_)⟩
    rw [pairing_single]
    exact (hu (r b n) l i).symm
  · intro η hη
    obtain ⟨d,hd⟩ := h₂ η hη
    exact ⟨d, fun b => (hd b).congr' (Eventually.of_forall fun n => (hgen (r b n) η).symm)⟩
  · exact fun b => (h₃ b).congr' (Eventually.of_forall fun n => (hgen (r b n) ξ).symm)

end BL.Q5

