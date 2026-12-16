module

public import KeranenAdditive.Kernel.Induction
public import KeranenAdditive.Statement

@[expose] public section

/-
  Theorem 1 and Corollary 2.
-/
namespace KeranenAdditive

/-- **Theorem 1.** Every nonzero integer vector with coordinate sum 0 is the difference of the letter
  counts of two adjacent equal-length blocks of Keränen's word. -/
theorem every_difference_proof (v : Fin 4 → Int) (hsum : v 0 + v 1 + v 2 + v 3 = 0)
    (hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0) : Realised v := by
  have hs : (⟨v 0, v 1, v 2, v 3⟩ : V4).sum = 0 := by simp only [V4.sum]; omega
  have hz : (⟨v 0, v 1, v 2, v 3⟩ : V4) ≠ ⟨0, 0, 0, 0⟩ := by
    intro h; simp only [V4.mk.injEq] at h; omega
  obtain ⟨i, m, hm, hd⟩ := Kern.every_differenceK _ hs hz
  refine ⟨i, m, hm, ?_⟩
  rw [dV_eq] at hd
  simp only [V4.mk.injEq] at hd
  obtain ⟨h0, h1, h2, h3⟩ := hd
  intro c
  match c with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-- **Corollary 2.** For every assignment of integers to the four letters, Keränen's word contains an
  additive square: two adjacent blocks of equal length with equal weight sums. -/
theorem additive_square_proof (w : Fin 4 → Int) :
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
  obtain ⟨i, m, hm, hv⟩ := every_difference_proof v hsum hne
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
