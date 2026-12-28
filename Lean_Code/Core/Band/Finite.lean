import Lean_Code.Core.Band.Disjoint

/-! # Finite sums of disjoint vectors -/

open Finset
namespace BL
variable {X ι : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

theorem DisjointVec.sum_right {x : X} (s : Finset ι) (v : ι → X)
    (h : ∀ i ∈ s, DisjointVec x (v i)) : DisjointVec x (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact DisjointVec.zero_right _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add_right (ih (fun _ hm => h _ (mem_insert_of_mem hm)))

theorem abs_sum_of_disjoint (s : Finset ι) (v : ι → X)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → DisjointVec (v i) (v j)) :
    |∑ i ∈ s, v i| = ∑ i ∈ s, |v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : DisjointVec (v i) (∑ j ∈ s, v j) :=
      DisjointVec.sum_right s v fun j hj =>
        h _ (mem_insert_self i s) _ (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    rw [sum_insert hi, sum_insert hi, hd.abs_add, ih]
    exact fun _ ha _ hb => h _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)

end BL
