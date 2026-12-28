import Lean_Code.Dyadic.Trees.Special

/-! # One-sided separation of positive block sequences -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8

/-- Domination with nonnegative coefficients. For successive positive vectors
this already controls every real coefficient family. -/
def Dominates (u v : ℕ → Vec) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i, 0 ≤ c i) →
    gauge (∑ i ∈ s, c i • u i) ≤ K * gauge (∑ i ∈ s, c i • v i)

def Lower (u : ℕ → Vec) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ gauge (u i)

def LongAverages (v : ℕ → Vec) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ᶠ i in atTop, ∃ l ≥ k, Average (v i) l C

def Separated (u v : ℕ → Vec) : Prop :=
  ∀ i j, Disjoint (u i).support (v j).support

def Positive (u : ℕ → Vec) : Prop := ∀ i, 0 ≤ u i

theorem Lower.nonzero {u : ℕ → Vec} (h : Lower u) (i : ℕ) : u i ≠ 0 := by
  obtain ⟨a,ha,hle⟩ := h
  exact mt gauge_eq_zero.mpr (ha.trans_le (hle i)).ne'

theorem Separated.witness {u v : ℕ → Vec} (h : Separated u v) :
    ∃ S : Set ℕ, (∀ i, InSet S (u i)) ∧ ∀ i, InSet Sᶜ (v i) := by
  refine ⟨{k | ∃ i, k ∈ (u i).support}, fun i k hk => ⟨i,hk⟩, ?_⟩
  rintro j k hk ⟨i,hi⟩
  exact disjoint_left.mp (h i j) hi hk

open BL.Q8.Tree

theorem Paired.le {u v : ℕ → Vec} {K : ℝ}
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i, 0 ≤ c i) →
      gauge (∑ i ∈ s, c i • u i) ≤ K * gauge (∑ i ∈ s, c i • v i))
    {x y : Vec} (hp : Paired u v x y) : gauge x ≤ K * gauge y := by
  obtain ⟨s,c,hc,rfl,rfl⟩ := hp
  exact h _ _ hc

/-- A long-average sequence cannot dominate a disjointly supported block
sequence. The orientation matters in the operator applications. -/
theorem oneSided {u v : ℕ → Vec} (hu : Blocks u) (hv : Blocks v) (hu₀ : Positive u)
    (hlu : Lower u) (hlv : Lower v) (hs : Separated u v) (ha : LongAverages v) :
    ¬ Dominates u v := by
  rintro ⟨K,hK,hd⟩
  obtain ⟨C,hC,havg⟩ := ha
  obtain ⟨S,hS,hS'⟩ := hs.witness
  have hull := hu.after hlu.nonzero
  obtain ⟨a,ha,hlo⟩ := hlu
  refine pool_contradiction (u := u) (v := v) (S := S) (a := a/2) ?_ (half_pos ha)
    hC K hK (fun _ _ hp => hp.le hd)
  intro n
  obtain ⟨i,hi,l,hl,hi'⟩ := ((eventually_ge_atTop n).and (havg (cap n))).exists
  refine ⟨u i,v i,⟨Paired.base _ _ _,hu₀ i,hi'.positive,hS i,hS' i⟩,(hull i).weaken hi,
    (hv.after hlv.nonzero i).weaken hi,(half_lt_self ha).trans_le (hlo i),hi'.bound,?_⟩
  exact fun t _ hf ht htn => hi'.low hC hf ht ((cap_strict.monotone htn.le).trans hl)

theorem Dominates.all {u v : ℕ → Vec} (h : Dominates u v)
    (hu : Blocks u) (hv : Blocks v) (hu₀ : Positive u) (hv₀ : Positive v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      gauge (∑ i ∈ s, c i • u i) ≤ K * gauge (∑ i ∈ s, c i • v i) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  intro s c
  rw [gauge_mix (hu.on _) c, gauge_mix (hv.on _) c]
  simp only [abs_of_nonneg (hu₀ _), abs_of_nonneg (hv₀ _)]
  exact hh s _ (fun i => abs_nonneg _)

end BL.Q8
end
