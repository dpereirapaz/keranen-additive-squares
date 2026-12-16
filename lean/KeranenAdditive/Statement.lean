module

public import KeranenAdditive.Basic

@[expose] public section

/-
  Definitions used in the statements of Theorem 1 and Corollary 2 (proved in Main).
-/
namespace KeranenAdditive

theorem letter_val (n : Nat) : (letter n).val = K n := Nat.mod_eq_of_lt (K_lt n)

theorem wsum_eq (w : Fin 4 → Int) (i m : Nat) :
    wsum w i m = w 0 * ((cnt 0 (i + m) : Int) - cnt 0 i) + w 1 * ((cnt 1 (i + m) : Int) - cnt 1 i)
      + w 2 * ((cnt 2 (i + m) : Int) - cnt 2 i) + w 3 * ((cnt 3 (i + m) : Int) - cnt 3 i) := by
  induction m with
  | zero => simp [wsum]
  | succ m ih =>
    have e : i + (m + 1) = (i + m) + 1 := by omega
    rw [e]
    simp only [wsum, cnt, ih]
    have hk := K_lt (i + m)
    have : K (i + m) = 0 ∨ K (i + m) = 1 ∨ K (i + m) = 2 ∨ K (i + m) = 3 := by omega
    rcases this with h | h | h | h <;>
      simp [letter, h] <;> grind

end KeranenAdditive
