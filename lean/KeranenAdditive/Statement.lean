import KeranenAdditive.Basic
/-
  Statements of Theorem 1 and Corollary 2, and the derivation of Corollary 2 from Theorem 1.
-/
namespace KeranenAdditive

/-- The letter of K at position n, as an element of Fin 4. -/
def letter (n : Nat) : Fin 4 := ⟨K n % 4, Nat.mod_lt _ (by decide)⟩

theorem letter_val (n : Nat) : (letter n).val = K n := Nat.mod_eq_of_lt (K_lt n)

/-- v is realised: there are adjacent blocks x = K[i, i+m), y = K[i+m, i+2m), m ≥ 1,
  with P(x) − P(y) = v (P = vector of letter counts). -/
def Realised (v : Fin 4 → Int) : Prop :=
  ∃ i m : Nat, 0 < m ∧ ∀ c : Fin 4, delta c.val i (i + m) (i + 2 * m) = v c

/-- **Theorem 1.** Every nonzero integer vector with coordinate sum 0 is the difference of the letter
  counts of two adjacent equal-length blocks of Keränen's word. (Proof: in progress.) -/
theorem every_difference (v : Fin 4 → Int) (hsum : v 0 + v 1 + v 2 + v 3 = 0)
    (hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0) : Realised v := by
  sorry

/-- Sum of the weights of the block K[i, i + m). -/
def wsum (w : Fin 4 → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => wsum w i m + w (letter (i + m))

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

/-- **Corollary 2.** For every assignment of integers to the four letters, Keränen's word contains an
  additive square: two adjacent blocks of equal length with equal weight sums. -/
theorem additive_square (w : Fin 4 → Int) :
    ∃ i m : Nat, 0 < m ∧ wsum w i m = wsum w (i + m) m := by
  -- a nonzero zero-sum vector orthogonal to w
  let v : Fin 4 → Int :=
    if w 0 = w 1 then fun c => if c = 0 then 1 else if c = 1 then -1 else 0
    else fun c => if c = 0 then w 1 - w 2 else if c = 1 then w 2 - w 0 else if c = 2 then w 0 - w 1 else 0
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    by_cases h : w 0 = w 1 <;> simp [v, h] <;> omega
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_cases h : w 0 = w 1
    · left; simp [v, h]
    · right; right; left; simp [v, h]; omega
  have horth : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 + w 3 * v 3 = 0 := by
    by_cases h : w 0 = w 1
    · simp [v, h]; omega
    · simp [v, h]; grind
  obtain ⟨i, m, hm, hv⟩ := every_difference v hsum hne
  refine ⟨i, m, hm, ?_⟩
  rw [wsum_eq, wsum_eq]
  have e : i + m + m = i + 2 * m := by omega
  rw [e]
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  simp only [delta] at h0 h1 h2 h3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have h3' : (3 : Fin 4).val = 3 := rfl
  rw [h3'] at h3
  grind

end KeranenAdditive
