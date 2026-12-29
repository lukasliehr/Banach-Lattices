import Lean_Code.CM.Model.Free

/-! A trace model with common index set for all auxiliary coordinates.
Only continuity at the zero fibre and the prescribed diagonal is imposed. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM

abbrev Bits := Set (Set ℕ)
abbrev Pt := Free × Bits
abbrev FinPt := Free × Finset (Set ℕ)
def finitePt (t : FinPt) : Pt := (t.1, t.2)

def Approaches (q r : Free) (L : Filter Pt) : Prop :=
  (r = q ∨ ∀ᶠ u in L, u.1 = r) ∧
  ∀ A : Set ℕ, A ∉ q.val → ∀ᶠ u in L, (A ∈ u.2 ↔ A ∈ r.val)

def Trace (q : Free) (f : ℕ → ℝ) (z : Pt → ℝ) : Prop :=
  ∀ r L, Approaches q r L → ∃ c : ℝ, Tendsto f r.filt (𝓝 c) ∧ Tendsto z L (𝓝 c)

namespace Trace
variable {q r : Free} {L : Filter Pt}
variable {f g : ℕ → ℝ} {z y : Pt → ℝ}

theorem const (q : Free) (c : ℝ) : Trace q (fun _ => c) (fun _ => c) :=
  fun _ _ _ => ⟨_,tendsto_const_nhds,tendsto_const_nhds⟩

theorem zero (q : Free) : Trace q 0 0 := const q 0

theorem null (q : Free) (h : Tendsto f atTop (𝓝 0)) : Trace q f 0 :=
  fun r _ _ => ⟨0,h.mono_left r.property,tendsto_const_nhds⟩

theorem add (h : Trace q f z) (h' : Trace q g y) :
    Trace q (fun i => f i + g i) (fun t => z t + y t) := by
  intro r L ha
  obtain ⟨_,a,b⟩ := h r L ha
  obtain ⟨_,c,d⟩ := h' r L ha
  exact ⟨_,a.add c,b.add d⟩

theorem mul (h : Trace q f z) (h' : Trace q g y) :
    Trace q (fun i => f i * g i) (fun t => z t * y t) := by
  intro r L ha
  obtain ⟨_,a,b⟩ := h r L ha
  obtain ⟨_,c,d⟩ := h' r L ha
  exact ⟨_,a.mul c,b.mul d⟩

theorem scale (h : Trace q f z) (a : ℝ) :
    Trace q (fun i => a * f i) (fun t => a * z t) := (const q a).mul h

theorem sup (h : Trace q f z) (h' : Trace q g y) :
    Trace q (fun i => max (f i) (g i)) (fun t => max (z t) (y t)) := by
  intro r L ha
  obtain ⟨_,a,b⟩ := h r L ha
  obtain ⟨_,c,d⟩ := h' r L ha
  exact ⟨_,a.max c,b.max d⟩

theorem inf (h : Trace q f z) (h' : Trace q g y) :
    Trace q (fun i => min (f i) (g i)) (fun t => min (z t) (y t)) := by
  intro r L ha
  obtain ⟨_,a,b⟩ := h r L ha
  obtain ⟨_,c,d⟩ := h' r L ha
  exact ⟨_,a.min c,b.min d⟩

theorem congr (h : Trace q f z) (hf : ∀ i, g i = f i) (hz : ∀ t, y t = z t) :
    Trace q g y := by rwa [funext hf, funext hz]

theorem out (h : Trace q f z) (ha : Approaches q r L) :
    Tendsto z L (𝓝 (r.tr f)) := by
  obtain ⟨a,ht,hz⟩ := h _ _ ha
  rwa [Free.tr,ht.limUnder_eq]

theorem closed (hb : Bounded f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g y, Trace q g y ∧
      (∀ i, |f i - g i| ≤ ε) ∧ (∀ t, |z t - y t| ≤ ε)) :
    Trace q f z := by
  intro r L ha
  refine ⟨r.tr f, r.tends hb, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨g,y,hg,h1,h2⟩ := h (ε/4) (by linarith)
  obtain ⟨c,hc,hy⟩ := hg r L ha
  have hc' : |r.tr f - c| ≤ ε / 4 :=
    le_of_tendsto ((r.tends hb).sub hc).abs (Filter.Eventually.of_forall h1)
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/4) (by linarith)] with u hu
  rw [Real.dist_eq] at hu ⊢
  obtain ⟨a,b⟩ := abs_le.mp (h2 u)
  obtain ⟨d,e⟩ := abs_le.mp hc'
  obtain ⟨j,k⟩ := abs_lt.mp hu
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Trace

def pullPt (j : Forward) (u : Pt) : Pt :=
  (push j u.1, {A | j.val ⁻¹' A ∈ u.2})

theorem Trace.pull {j : Forward} {q : Free} {f : ℕ → ℝ} {z : Pt → ℝ}
    (h : Trace (push j q) f z) :
    Trace q (fun i => f (j.val i)) (fun t => z (pullPt j t)) := by
  intro r L hr
  have ha : Approaches (push j q) (push j r) (Filter.map (pullPt j) L) := by
    refine ⟨?_,fun A hA => ?_⟩
    · rcases hr.1 with hq|hv
      · exact Or.inl (congrArg _ hq)
      · exact Or.inr (eventually_map.mpr (hv.mono (fun _ he => congrArg (push j) he)))
    · exact eventually_map.mpr (hr.2 (j.val ⁻¹' A) hA)
  obtain ⟨a,hf,hz⟩ := h _ _ ha
  exact ⟨a,tendsto_map'_iff.mp (show Tendsto f (Filter.map j.val r.filt) (𝓝 a) from hf),
    tendsto_map'_iff.mp hz⟩

theorem approach_zero {q : Free} {f : ℕ → FinPt}
    (h : Pairwise (fun i j => Disjoint (f i).2 (f j).2)) :
    Approaches q q (Filter.map (fun i => finitePt (f i)) atTop) := by
  refine ⟨Or.inl rfl,fun A hA => eventually_map.mpr ?_⟩
  by_cases hA' : ∃ i, A ∈ (f i).2
  · obtain ⟨i,hi⟩ := hA'
    filter_upwards [eventually_gt_atTop i] with j hj
    exact iff_of_false (fun h' => Finset.disjoint_left.mp (h hj.ne) hi h') hA
  · push Not at hA'
    exact Filter.Eventually.of_forall fun i => iff_of_false (hA' i) hA

def origin (q : Free) : Pt := (q,∅)

theorem Trace.at_origin {q : Free} {f z} (h : Trace q f z) : z (origin q) = q.tr f := by
  have ha : Approaches q q (pure (origin q)) :=
    ⟨Or.inl rfl, fun _ hA => eventually_pure.mpr (iff_of_false (by simp [origin]) hA)⟩
  exact tendsto_nhds_unique (tendsto_pure_nhds _ _) (h.out ha)

theorem Trace.vanish {q : Free} {f z} (h : Trace q f z)
    {t : ℕ → FinPt} (ht : Pairwise (fun i j => Disjoint (t i).2 (t j).2)) :
    Tendsto (fun n => z (finitePt (t n)) - z (origin q)) atTop (𝓝 0) := by
  have hg := tendsto_map'_iff.mp (h.out (approach_zero ht))
  rw [h.at_origin]
  simpa only [Function.comp_def,sub_self] using hg.sub_const (q.tr f)

theorem Trace.approximate {q : Free} {f z} (h : Trace q f z) (r : Free)
    {F : Finset (Set ℕ)} (hF : ∀ A ∈ F, A ∉ q.val → A ∉ r.val) {a : ℝ}
    (ha : Tendsto f r.filt (𝓝 a)) {b : ℝ} (hb : b < a) :
    ∃ t : FinPt, Disjoint t.2 F ∧ b < z (finitePt t) := by
  let t (E : Finset (Set ℕ)) : FinPt := (r, E.filter (fun A => A ∉ q.val ∧ A ∈ r.val))
  have hs : Approaches q r (Filter.map (fun E => finitePt (t E)) atTop) := by
    refine ⟨Or.inr (eventually_map.mpr (Filter.Eventually.of_forall fun _ => rfl)),
      fun A hA => eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop ({A} : Finset (Set ℕ))] with E hE
    have hmem : A ∈ E := hE (by simp)
    simp [finitePt, t, hmem,hA]
  have hy := tendsto_map'_iff.mp (h.out hs)
  rw [Free.tr,ha.limUnder_eq] at hy
  obtain ⟨E,hE⟩ := (hy.eventually (lt_mem_nhds hb)).exists
  exact ⟨t E,Finset.disjoint_left.mpr fun A hA ha =>
    hF A ha (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hA).2.2,hE⟩

end BL.CM
