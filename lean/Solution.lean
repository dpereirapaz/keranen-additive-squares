module

public import KeranenAdditive

@[expose] public section

/-!
# Proved solution

The declarations below have exactly the statements of their counterparts in `Challenge.lean`. Their
proofs come from the development in `KeranenAdditive/`.
-/

namespace KeranenAdditive

/-- **Theorem 1.** Every nonzero integer vector with coordinate sum 0 is the difference of the letter
  counts of two adjacent equal-length blocks of Keränen's word. -/
theorem every_difference (v : Fin 4 → Int) (hsum : v 0 + v 1 + v 2 + v 3 = 0)
    (hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0) : Realised v := by
  exact every_difference_proof v hsum hne

/-- **Corollary 2.** For every assignment of integers to the four letters, Keränen's word contains an
  additive square: two adjacent blocks of equal length with equal weight sums. -/
theorem additive_square (w : Fin 4 → Int) :
    ∃ i m : Nat, 0 < m ∧ wsum w i m = wsum w (i + m) m := by
  exact additive_square_proof w

end KeranenAdditive
