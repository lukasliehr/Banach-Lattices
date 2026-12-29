import Lean_Code.RK.Defs
import Lean_Code.AM.Selection.Order

/-!
# Scheduling requests at the initial ordinal of the continuum

Each request has a continuum of slots. A countable set of exclusions
at each earlier stage leaves an available label at the new stage, even
when the continuum is singular.
-/

open Cardinal Set
noncomputable section

namespace BL.RK

abbrev Rank := (#Bits).ord.ToType

theorem bits_card : #Bits = 𝔠 := Q5.Select.branch_card

theorem rank_card : #Rank = #Bits := mk_ord_toType _

private theorem available (i : Rank) (avoid : Iio i → Set Bits)
    (hc : ∀ j, (avoid j).Countable) : ∃ ξ, ∀ j, ξ ∉ avoid j := by
  have ht : (#Rank).ord = Ordinal.type (α := Rank) (· < ·) := by
    rw [rank_card]
    exact (Ordinal.type_toType _).symm
  have hi := (mk_Iio_lt i ht).trans_eq rank_card
  let c := max ℵ₀ #(Iio i)
  have he : #(⋃ j, avoid j) ≤ c := by
    refine (mk_iUnion_le avoid).trans
      ((mul_le_mul' (le_max_right _ _) ?_).trans_eq (Cardinal.mul_eq_self (le_max_left _ _)))
    exact ciSup_le' fun j =>
      (le_aleph0_iff_set_countable.mpr (hc j)).trans (le_max_left _ _)
  have hl : c < #Bits := max_lt (aleph0_lt_continuum.trans_eq bits_card.symm) hi
  obtain ⟨ξ, hξ⟩ := compl_nonempty_of_mk_lt_mk (he.trans_lt hl)
  exact ⟨ξ,fun j h => hξ (mem_iUnion.mpr ⟨j,h⟩)⟩

theorem schedule (R : Type) [Nonempty R] (hc : #R ≤ 𝔠)
    (bad : R → Bits → R → Set Bits) (hb : ∀ r b s, (bad r b s).Countable) :
    ∃ (req : Rank → R) (ξ : Rank → Bits),
      (∀ r, ¬ (ξ '' {i | req i = r}).Countable) ∧ Function.Injective ξ ∧
      ∀ i j, i < j → ξ j ∉ bad (req i) (ξ i) (req j) := by
  classical
  have hcard : #(R × Bits) ≤ #Rank := by
    rw [mk_prod,lift_id,lift_id,rank_card,bits_card]
    exact (mul_le_mul' hc le_rfl).trans_eq continuum_mul_self
  obtain ⟨e⟩ := hcard
  let req := fun i : Rank => (Function.invFun e i).1
  have he (r : R) (x : Bits) : req (e (r,x)) = r := by
    unfold req
    rw [Function.leftInverse_invFun e.injective (r,x)]
  let forbidden (i : Rank) (hist : ∀ j, j < i → Bits) (j : Iio i) :=
    insert (hist j.val j.property) (bad (req j.val) (hist j.val j.property) (req i))
  have ok (i : Rank) (hist : ∀ j, j < i → Bits) : ∃ ξ, ∀ j, ξ ∉ forbidden i hist j :=
    available i _ fun j => (hb _ _ _).insert _
  let next (i : Rank) (hist : ∀ j, j < i → Bits) := (ok i hist).choose
  let ξ : Rank → Bits := wellFounded_lt.fix (C := fun _ => Bits) next
  have step (i j : Rank) (h : i < j) : ξ j ≠ ξ i ∧ ξ j ∉ bad (req i) (ξ i) (req j) := by
    have hh : ξ j = next j (fun k _ => ξ k) := WellFounded.fix_eq wellFounded_lt next j
    rw [hh]
    have hn := (ok j (fun k _ => ξ k)).choose_spec ⟨i,h⟩
    exact ⟨fun h => hn (.inl h),fun h => hn (.inr h)⟩
  have hi : Function.Injective ξ := by
    intro i j h
    rcases lt_trichotomy i j with hl|hl|hl
    · exact ((step _ _ hl).1 h.symm).elim
    · exact hl
    · exact ((step _ _ hl).1 h).elim
  refine ⟨req,ξ,?_,hi,fun i j h => (step i j h).2⟩
  intro r h
  let F (x : Bits) := ξ (e (r,x))
  have hf : Function.Injective F := fun _ _ he => congrArg Prod.snd (e.injective (hi he))
  have hs : Set.range F ⊆ ξ '' {i | req i = r} := by
    rintro _ ⟨x,rfl⟩
    exact ⟨e (r,x),he r x,rfl⟩
  have hu : Uncountable Bits :=
    aleph0_lt_mk_iff.mp (aleph0_lt_continuum.trans_eq bits_card.symm)
  have hp := (h.mono hs).preimage hf
  rw [Set.preimage_range] at hp
  exact not_countable (Set.countable_univ_iff.mp hp)

end BL.RK
