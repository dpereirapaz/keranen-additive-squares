module

@[expose] public section

/-!
# Definitions used in the statements

This file must stay identical, definition for definition, to the definitions in `Challenge.lean`:
Comparator checks that every constant the statements use is the same in both.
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

end KeranenAdditive
