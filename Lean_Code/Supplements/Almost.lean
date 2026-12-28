import Lean_Code.Supplements.Almost.Cubes
import Lean_Code.Supplements.Almost.Range
import Lean_Code.Supplements.Almost.Sum

/-!
# Q1. Isometric embeddings with arbitrarily small projection excess

A common positive weight on the distinguished Hilbert component works
for every summand. It gives an equivalent norm on the source by taking
the norm of the sampled image. In this norm the finite cube estimates
are independent of both the dimension and the weight.
-/

namespace BL.Q1

namespace Almost

theorem block (w : Weight) {N : ℕ} (hN : 0 < N) (P : Patterns N) : Block w.a (X P) :=
  of_range (Y := Target w hN P) (U := X P) w.a w.pos (sample w hN P) (read w hN P)
    (read_sample w hN P) (sample_bound w hN P) (read_bound w hN P) (project_bound w hN P)
    (core P : Set (X P)) (generator_dense P) (finite_cube w hN P)

end Almost

/-- For every positive ε some local cube space of distortion at most two
embeds isometrically as the range of a projection of norm less than
1 + ε on a Banach lattice. It admits no complemented embedding into
any AM-space, even allowing a change of norm on the image. -/
theorem almost.{v} (ε : ℝ) (hε : 0 < ε) : Almost.Conclusion.{v} ε := by
  let w : Almost.Weight := ⟨min 1 (ε/2), lt_min zero_lt_one (half_pos hε), min_le_left _ _⟩
  have hw : w.a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  exact Almost.finish ε w.a hw fun n => Almost.block w (Nat.succ_pos n) (selected n)

end BL.Q1
