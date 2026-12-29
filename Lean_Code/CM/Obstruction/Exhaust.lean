import Lean_Code.CM.Obstruction.Bands

/-! Disjoint auxiliary sets are exhausted along disjoint finite evaluations. -/
open Filter Topology Set Classical
noncomputable section

namespace BL.CM.Probe
variable {m : ℕ}

private def fill (A : ℕ → Set Off) (x : ℕ → Row m) (b : Bin.X) (q : Orbit) (u : Pt) :=
  if h : ∃ i, inside (A i) q then El.val b h.choose * Row.aux (x h.choose) q u else 0

private def glue (A : ℕ → Set Off) (x : ℕ → Row m) (hx : ∀ i, x i ∈ band m (A i))
    (h1 : ∀ i, ‖x i‖ ≤ 1) : Bin.X →L[ℝ] Row m :=
  El.op (rowSpec m) 1 zero_le_one (fun b => Row.pair 0 (fill A x b))
    (by
      rintro b c (n|⟨q,u⟩)
      · simp [Row.pair]
      · simp only [Row.pair,fill,El.add]
        split <;> simp [add_mul])
    (by
      rintro c b (n|⟨q,u⟩)
      · simp [Row.pair]
      · simp only [Row.pair,fill,El.smul]
        split <;> simp [mul_assoc])
    (by
      intro b q
      simp only [Row.pair,Pi.zero_apply,mul_zero,fill]
      by_cases hg : ∃ i, inside (A i) q
      · simp only [dif_pos hg]
        exact ((trace_zero (mem_band.mp (hx hg.choose)).1 q).scale (El.val b hg.choose)).congr
          (by simp) (fun _ => rfl)
      · simp only [dif_neg hg]
        exact Trace.zero _)
    (by
      rintro b (n|⟨q,u⟩)
      · simp [Row.pair]
      simp only [Row.pair,fill,one_mul]
      split
      next h =>
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          ((Row.aux_le _ _ _).trans (h1 _))).trans (El.le _ _)
      · simp)

private theorem glue_e (A : ℕ → Set Off) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (x : ℕ → Row m) (hx : ∀ i, x i ∈ band m (A i)) (h1 : ∀ i, ‖x i‖ ≤ 1) (n) :
    glue A x hx h1 (Bin.e n) = x n := by
  obtain ⟨hs,ha⟩ := mem_band.mp (hx n)
  refine Row.eq (fun i => (hs i).symm) (fun q u => ?_)
  change fill A x (Bin.e n) q u = _
  unfold fill
  split
  next h =>
    rw [Bin.eval_e]
    split
    next he => rw [he,one_mul]
    next he =>
      rw [zero_mul,ha q _ u]
      have hq := h.choose_spec
      cases q with
      | none => exact False.elim hq
      | some a => exact Set.disjoint_left.mp (hd he) hq
  next h => exact (ha q (fun he => h ⟨n,he⟩) u).symm

theorem exhaust (P : Row m →L[ℝ] Row 0) (t : ℕ → FinPt) (A : ℕ → Set Off)
    (ht : Pairwise (fun i j => Disjoint (t i).2 (t j).2))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Tendsto (fun n => ρ P (t n) (A n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let D := {n | δ ≤ ρ P (t n) (A n)}
  have hf : D.Finite := by
    by_contra hinf
    have hu : (Set.ofPred (fun n => n ∈ D)).Infinite := hinf
    let r := Nat.nth (fun n => n ∈ D)
    have hr : StrictMono r := Nat.nth_strictMono hu
    have hρ (n) : δ ≤ ρ P (t (r n)) (A (r n)) := Nat.nth_mem_of_infinite hu n
    have pick (i : ℕ) : ∃ x ∈ band m (A (r i)), ‖x‖ ≤ 1 ∧ δ/2 < ν P (t (r i)) x := by
      by_contra! h
      have hh := ρ_le P (t (r i)) (A (r i)) h
      linarith [hρ i]
    choose x hx h1 hv using pick
    let L := glue (A ∘ r) x hx h1
    have hd' : Pairwise (fun i j => Disjoint (A (r i)) (A (r j))) := fun _ _ h => hd (hr.injective.ne h)
    have ht' : Pairwise (fun i j => Disjoint (t (r i)).2 (t (r j)).2) := fun _ _ h => ht (hr.injective.ne h)
    apply Bin.phillips (fun i => (ν P (t (r i))).comp L) (δ := δ/12) (d := δ/2)
      (by positivity) (by linarith)
    · intro b _
      have h := (ν_null P (t := t ∘ r) ht' (L b)).abs
      rw [abs_zero] at h
      exact h.eventually (ge_mem_nhds (by positivity))
    · intro i
      rw [ContinuousLinearMap.comp_apply, show L (Bin.e i) = _ from glue_e _ hd' x hx h1 i]
      exact (hv i).le.trans (le_abs_self _)
  have he := hf.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at he
  filter_upwards [he] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ρ_nn _ _ _)]
  exact lt_of_not_ge hn

end BL.CM.Probe
