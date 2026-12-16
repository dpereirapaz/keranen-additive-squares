module

@[expose] public section

/-!
# Every integer weighting of Keränen's word contains an additive square

Keränen's word `K` is the fixed point, starting with the letter 0, of the 85-uniform morphism on the
alphabet {0, 1, 2, 3} that sends the letter `c` to `ρ_c(p)`, where `p` is Keränen's 85-letter word `g₈₅`
and `ρ_c` adds `c` modulo 4 to every letter. `K` is abelian-square-free (Keränen 1992).

For a block `x` of `K`, write `P(x) ∈ ℤ⁴` for its vector of letter counts.

* **Theorem 1** (`every_difference`): every nonzero `v ∈ ℤ⁴` with coordinate sum 0 equals `P(x) − P(y)`
  for two adjacent blocks `x = K[i, i+m)`, `y = K[i+m, i+2m)` of the same length `m ≥ 1`.
* **Corollary 2** (`additive_square`): for every map `w : {0,1,2,3} → ℤ`, the word `w(K)` contains an
  additive square: two adjacent blocks of the same length with the same sum.

Only Lean core is imported. The definitions below are copied verbatim from the proof development.
-/

namespace KeranenAdditive

/-- Keränen's 85-letter word g₈₅(a), with the letters a, b, c, d written 0, 1, 2, 3. -/
def p : List Nat :=
  [0, 1, 2, 0, 2, 3, 2, 1, 2, 3, 2, 0, 3, 2, 3, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 1, 3, 1,
   2, 1, 0, 2, 1, 2, 3, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 3, 2, 1, 2, 3, 2, 0, 2, 3, 1, 2, 1, 0,
   2, 1, 2, 3, 2, 0, 2, 3, 2, 1, 3, 2, 3, 0, 3, 1, 3, 2, 1, 2, 0]

/-- The r-th letter of p (0 outside the word, never used there). -/
def pAt (r : Nat) : Nat := p.getD r 0

/-- φ(c) = ρ_c(p): the r-th letter of the image of letter c. -/
def phi (c r : Nat) : Nat := (pAt r + c) % 4

/-- The fixed point K = φ(K) starting with 0: K[85x + r] = φ(K[x])[r]. -/
def K : Nat → Nat
  | 0 => 0
  | n + 1 => phi (K ((n + 1) / 85)) ((n + 1) % 85)
decreasing_by omega

/-- Number of letters c among the first n letters of K. -/
def cnt (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt c n + (if K n = c then 1 else 0)

/-- Generalised difference Δ_c(i, j, k) = 2 C_c(j) − C_c(i) − C_c(k). -/
def delta (c i j k : Nat) : Int := 2 * (cnt c j : Int) - cnt c i - cnt c k

/-- The letter of K at position n, as an element of Fin 4. -/
def letter (n : Nat) : Fin 4 := ⟨K n % 4, Nat.mod_lt _ (by decide)⟩

/-- v is realised: there are adjacent blocks x = K[i, i+m), y = K[i+m, i+2m), m ≥ 1,
  with P(x) − P(y) = v (P = vector of letter counts). -/
def Realised (v : Fin 4 → Int) : Prop :=
  ∃ i m : Nat, 0 < m ∧ ∀ c : Fin 4, delta c.val i (i + m) (i + 2 * m) = v c

/-- Sum of the weights of the block K[i, i + m). -/
def wsum (w : Fin 4 → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => wsum w i m + w (letter (i + m))

/-- **Theorem 1.** Every nonzero integer vector with coordinate sum 0 is the difference of the letter
  counts of two adjacent equal-length blocks of Keränen's word. -/
theorem every_difference (v : Fin 4 → Int) (hsum : v 0 + v 1 + v 2 + v 3 = 0)
    (hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0) : Realised v := by
  sorry

/-- **Corollary 2.** For every assignment of integers to the four letters, Keränen's word contains an
  additive square: two adjacent blocks of equal length with equal weight sums. -/
theorem additive_square (w : Fin 4 → Int) :
    ∃ i m : Nat, 0 < m ∧ wsum w i m = wsum w (i + m) m := by
  sorry

end KeranenAdditive
