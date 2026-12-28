import Lean_Code.Dyadic.Fredholm.Split

/-!
# Index arithmetic on a binary tree of projections

For both trees it suffices to assume idempotence at every vertex and
that every parent is the sum of its children.
-/

open Module ContinuousLinearMap
noncomputable section

namespace BL.Q3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : (E →L[ℝ] E) → Prop} {P Q P₀ P₁ Q₀ Q₁ : E →L[ℝ] E}

/-- Index of the parent as the sum of the two children's indices. The
extension of the reverse map composed with the block diagonal map
has perturbation Q ((P₀ - Q₀) Q₀ + (P₁ - Q₁) Q₁). -/
theorem ProjectionPair.children (h : ProjectionPair S P Q) (hs : Inessential S)
    (h₀ : ProjectionPair S P₀ Q₀) (h₁ : ProjectionPair S P₁ Q₁)
    (hp : P = P₀ + P₁) (hq : Q = Q₀ + Q₁) :
    relativeIndex P Q = relativeIndex P₀ Q₀ + relativeIndex P₁ Q₁ := by
  let _ := h₀.first.isClosed_range.completeSpace_coe
  let _ := h₀.second.isClosed_range.completeSpace_coe
  let _ := h₁.first.isClosed_range.completeSpace_coe
  let _ := h₁.second.isClosed_range.completeSpace_coe
  have p : ProjectionSplit P P₀ P₁ := ⟨h.first,h₀.first,h₁.first,hp⟩
  have q : ProjectionSplit Q Q₀ Q₁ := ⟨h.second,h₀.second,h₁.second,hq⟩
  let D := (between P₀ Q₀).prodMap (between P₁ Q₁)
  let A := p.merge.toContinuousLinearMap.comp (D.comp q.merge.symm.toContinuousLinearMap)
  obtain ⟨hd,hdi⟩ := direct_sum (h₀.indices hs).1 (h₁.indices hs).1
  obtain ⟨hdq,hdqi⟩ := products (index_of_equiv q.merge.symm).1 hd
  obtain ⟨ha,hai⟩ := products hdq (index_of_equiv p.merge).1
  have hidx : fredholmIndex A = relativeIndex P₀ Q₀ + relativeIndex P₁ Q₁ := by
    refine hai.trans ?_
    rw [(index_of_equiv p.merge).2,zero_add,hdqi,(index_of_equiv q.merge.symm).2,add_zero]
    exact hdi
  have ht := hs.perturb (hs.left Q (hs.add
    ((h₀.symm hs).stable h₀.diff) ((h₁.symm hs).stable h₁.diff)))
  have hz : IndexZero ((between Q P).comp A) := by
    apply index_zero_on_summand h.second _ ht
    intro x z
    change x.val + z.val + Q ((P₀ (Q₀ (x.val + z.val)) - Q₀ (Q₀ (x.val + z.val))) +
      (P₁ (Q₁ (x.val + z.val)) - Q₁ (Q₁ (x.val + z.val)))) =
      Q (P₀ (Q₀ x.val) + P₁ (Q₁ x.val)) + z.val
    rw [map_add Q₀,map_add Q₁,q.left_ker,q.flip.left_ker,add_zero,add_zero,q.idem,q.flip.idem,
      sub_add_sub_comm,q.add,projection_fix q.parent x,map_sub,projection_fix q.parent x]
    abel
  have he : fredholmIndex (between Q P) + fredholmIndex A = 0 :=
    (products ha (h.indices hs).2.1).2.symm.trans hz.2
  exact (h.indices hs).2.2.trans ((eq_neg_of_add_eq_zero_right he).symm.trans hidx)

variable {ι : Type*}

/-- The two index identities together with Fredholmness at every vertex. -/
theorem indices (hs : Inessential S) (P Q : ι → E →L[ℝ] E)
    (root : ι) (l r : ι → ι) (h : ∀ i, ProjectionPair S (P i) (Q i))
    (hroot : P root = ContinuousLinearMap.id ℝ E)
    (hp : ∀ i, P i = P (l i) + P (r i)) (hq : ∀ i, Q i = Q (l i) + Q (r i)) :
    (∀ i, (between (P i) (Q i)).IsFredholm ∧ (between (Q i) (P i)).IsFredholm ∧
      relativeIndex (P i) (Q i) = -relativeIndex (Q i) (P i)) ∧
    relativeIndex (P root) (Q root) = -(finrank ℝ (E ⧸ (Q root).range) : ℤ) ∧
    ∀ i, relativeIndex (P i) (Q i) =
      relativeIndex (P (l i)) (Q (l i)) + relativeIndex (P (r i)) (Q (r i)) :=
  ⟨fun i => (h i).indices hs, (h root).root hs hroot,
    fun i => (h i).children hs (h (l i)) (h (r i)) (hp i) (hq i)⟩

/-- If the root misses a finite nonzero number of dimensions, one
branch of the tree supports a sequence of normalized kernel vectors. -/
theorem negative_branch (hs : Inessential S) (P Q : ι → E →L[ℝ] E)
    (root : ι) (l r : ι → ι) (h : ∀ i, ProjectionPair S (P i) (Q i))
    (hroot : P root = ContinuousLinearMap.id ℝ E)
    (hp : ∀ i, P i = P (l i) + P (r i)) (hq : ∀ i, Q i = Q (l i) + Q (r i))
    (hd : 0 < finrank ℝ (E ⧸ (Q root).range)) :
    ∃ (I : ℕ → ι) (x : ℕ → E), I 0 = root ∧ (∀ n, I (n+1) = l (I n) ∨ I (n+1) = r (I n)) ∧
      ∀ n, relativeIndex (P (I n)) (Q (I n)) < 0 ∧
        ‖x n‖ = 1 ∧ P (I n) (x n) = x n ∧ Q (I n) (x n) = 0 := by
  obtain ⟨_,hk₀,hk⟩ := indices hs P Q root l r h hroot hp hq
  let k := fun i => relativeIndex (P i) (Q i)
  let next := fun i => if k (l i) < 0 then l i else r i
  have hn (i : ι) (hi : k i < 0) : k (next i) < 0 := by
    have he : k i = k (l i) + k (r i) := hk i
    unfold next
    split <;> omega
  let I := fun n : ℕ => next^[n] root
  have hsucc (n : ℕ) : I (n+1) = next (I n) := Function.iterate_succ_apply' _ _ _
  have hn' (n : ℕ) : k (I n) < 0 := by
    induction n with
    | zero =>
      change relativeIndex (P root) (Q root) < 0
      omega
    | succ n ih =>
      rw [hsucc]
      exact hn _ ih
  choose x hx using fun n => (h (I n)).unit hs (hn' n)
  refine ⟨I,x,rfl,?_,fun n => ⟨hn' n,hx n⟩⟩
  intro n
  rw [hsucc]
  unfold next
  split <;> simp

end BL.Q3
