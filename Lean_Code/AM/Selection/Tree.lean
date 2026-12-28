import Lean_Code.AM.Selection.Defs

/-!
# The binary tree of supports

All prefixes are elements of one countable type. Each branch has infinitely
many nodes. Beyond finitely many nodes the branch is contained in the set
cut out by each of its fixed prefixes.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

abbrev Word := Σ n : ℕ, Fin n → Bool

def stem (ξ : Branch) (n : ℕ) : Word := ⟨n, fun i => ξ i.val⟩

private def encode : Word ↪ ℕ :=
  ⟨(exists_injective_nat Word).choose, (exists_injective_nat Word).choose_spec⟩

private def decode (l : ℕ) : Word := Function.invFun encode l

private def bits (l i : ℕ) : Bool :=
  if h : i < (decode l).1 then (decode l).2 ⟨i,h⟩ else false

def node (ξ : Branch) (n : ℕ) := encode (stem ξ n)

def path (ξ : Branch) : Set ℕ := range (node ξ)

def cone (w : Word) : Set ℕ := {l | (fun i : Fin w.1 => bits l i.val) = w.2}

theorem path_infinite (ξ : Branch) : (path ξ).Infinite := by
  refine infinite_range_of_injective (f := node ξ) ?_
  exact fun _ _ h => congrArg Sigma.fst (encode.injective h)

theorem path_sequence (ξ : Branch) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, r n ∈ path ξ := by
  have h : (Set.ofPred (fun n => n ∈ path ξ)).Infinite := path_infinite ξ
  exact ⟨_, Nat.nth_strictMono h, Nat.nth_mem_of_infinite h⟩

theorem path_tail (ξ : Branch) (k : ℕ) :
    ∃ N : ℕ, ∀ l ∈ path ξ, N ≤ l → l ∈ cone (stem ξ k) := by
  refine ⟨(Finset.range k).sup (node ξ) + 1, ?_⟩
  rintro _ ⟨n, rfl⟩ hl
  have hn : k ≤ n := by
    by_contra! h
    exact (Nat.not_succ_le_self _) (hl.trans (Finset.le_sup (f := node ξ) (Finset.mem_range.mpr h)))
  have he : decode (node ξ n) = stem ξ n := Function.leftInverse_invFun encode.injective _
  change (fun i : Fin k => bits (node ξ n) i.val) = (fun i => ξ i.val)
  funext i
  unfold bits
  rw [he, dif_pos (show i.val < (stem ξ n).1 from i.isLt.trans_le hn)]
  rfl

theorem separate (F : Finset Branch) :
    ∃ k : ℕ, ∀ ξ ∈ F, ∀ η ∈ F, ξ ≠ η → Disjoint (cone (stem ξ k)) (cone (stem η k)) := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ ξ ∈ F, ∀ η ∈ F, ξ ≠ η →
      Disjoint (cone (stem ξ k)) (cone (stem η k)) := by
    apply (eventually_all_finset F).mpr
    intro ξ _
    apply (eventually_all_finset F).mpr
    intro η _
    by_cases h : ξ = η
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    filter_upwards [eventually_gt_atTop i] with k hk
    intro _
    refine Set.disjoint_left.mpr fun l hx hy => ?_
    have h₁ : bits l i = ξ i := congrFun hx ⟨i, hk⟩
    have h₂ : bits l i = η i := congrFun hy ⟨i, hk⟩
    exact hi (h₁.symm.trans h₂)
  exact h.exists

theorem path_inter {ξ η : Branch} (h : ξ ≠ η) : (path ξ ∩ path η).Finite := by
  classical
  obtain ⟨k, hk⟩ := separate {ξ, η}
  have hd := hk ξ (by simp) η (by simp) h
  obtain ⟨m, hm⟩ := path_tail ξ k
  obtain ⟨n, hn⟩ := path_tail η k
  apply (Set.finite_Iio (max m n)).subset
  intro l hl
  by_contra! he
  have hle : max m n ≤ l := le_of_not_gt he
  exact Set.disjoint_left.mp hd (hm l hl.1 ((le_max_left _ _).trans hle))
    (hn l hl.2 ((le_max_right _ _).trans hle))

end BL.Q5.Select
