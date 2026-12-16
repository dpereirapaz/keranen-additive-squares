module

public import KeranenAdditive.Defs

@[expose] public section

/-
  Keränen's 85-uniform abelian-square-free word and its prefix letter counts.
  No Mathlib: core Lean only.
-/
namespace KeranenAdditive

theorem p_length : p.length = 85 := by decide

theorem K_lt (n : Nat) : K n < 4 := by
  cases n with
  | zero => simp [K]
  | succ n => simp only [K, phi]; exact Nat.mod_lt _ (by decide)

/-- K is the fixed point of φ: letter 85x + r is letter r of φ(K x). -/
theorem K_fix (x r : Nat) (hr : r < 85) : K (85 * x + r) = phi (K x) r := by
  cases h : 85 * x + r with
  | zero =>
    have hx : x = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hx; subst hr0; simp [K, phi, pAt, p]
  | succ n =>
    simp only [K]
    have h1 : (n + 1) / 85 = x := by omega
    have h2 : (n + 1) % 85 = r := by omega
    rw [h1, h2]

/-- Q c d r: number of letters c among the first r letters of φ(d). -/
def Q (c d : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => Q c d r + (if phi d r = c then 1 else 0)

/-- The substitution matrix: M c d = number of letters c in φ(d) (circulant, columns sum to 85). -/
def M (c d : Nat) : Nat := Q c d 85

/-- Counting inside one block: the prefix of length 85x + r ends with r letters of φ(K x). -/
theorem cnt_block (c x r : Nat) (hr : r ≤ 85) :
    cnt c (85 * x + r) = cnt c (85 * x) + Q c (K x) r := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    have ih' := ih (by omega)
    show cnt c (85 * x + r + 1) = cnt c (85 * x) + Q c (K x) (r + 1)
    simp only [cnt, Q]
    rw [ih', K_fix x r (by omega)]
    omega

/-- The substitution matrix is the circulant matrix with first column (19, 21, 27, 18). -/
theorem M_values :
    M 0 0 = 19 ∧ M 1 0 = 21 ∧ M 2 0 = 27 ∧ M 3 0 = 18 ∧
    M 0 1 = 18 ∧ M 1 1 = 19 ∧ M 2 1 = 21 ∧ M 3 1 = 27 ∧
    M 0 2 = 27 ∧ M 1 2 = 18 ∧ M 2 2 = 19 ∧ M 3 2 = 21 ∧
    M 0 3 = 21 ∧ M 1 3 = 27 ∧ M 2 3 = 18 ∧ M 3 3 = 19 := by
  decide

/-- Parikh prefix counts under the substitution: C(85x) = M · C(x). -/
theorem cnt_mul (c x : Nat) :
    cnt c (85 * x) = M c 0 * cnt 0 x + M c 1 * cnt 1 x + M c 2 * cnt 2 x + M c 3 * cnt 3 x := by
  induction x with
  | zero => simp [cnt]
  | succ x ih =>
    have hb := cnt_block c x 85 (by omega)
    have e : 85 * (x + 1) = 85 * x + 85 := by omega
    rw [e, hb, ih]
    simp only [cnt]
    have hk := K_lt x
    show _ = M c 0 * (cnt 0 x + _) + M c 1 * (cnt 1 x + _) + M c 2 * (cnt 2 x + _) + M c 3 * (cnt 3 x + _)
    have : K x = 0 ∨ K x = 1 ∨ K x = 2 ∨ K x = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, M, Nat.mul_add] <;> omega

/-- The lifting formula for prefix counts: C(85x + r) = M · C(x) + Q_r(K x), for r ≤ 85. -/
theorem cnt_lift (c x r : Nat) (hr : r ≤ 85) :
    cnt c (85 * x + r) =
      M c 0 * cnt 0 x + M c 1 * cnt 1 x + M c 2 * cnt 2 x + M c 3 * cnt 3 x + Q c (K x) r := by
  rw [cnt_block c x r hr, cnt_mul]

/-- **Lemma 4 (lifting).** For shifts s₁, s₂, s₃ ≤ 84, the difference of the lifted triple is
  M · Δ plus the correction 2 Q(K j, s₂) − Q(K i, s₁) − Q(K k, s₃); the lifted cut letters are
  φ(K i)[s₁], φ(K j)[s₂], φ(K k)[s₃]. -/
theorem lift (c i j k s₁ s₂ s₃ : Nat) (h₁ : s₁ < 85) (h₂ : s₂ < 85) (h₃ : s₃ < 85) :
    delta c (85 * i + s₁) (85 * j + s₂) (85 * k + s₃) =
      (M c 0 : Int) * delta 0 i j k + M c 1 * delta 1 i j k + M c 2 * delta 2 i j k
        + M c 3 * delta 3 i j k
        + (2 * (Q c (K j) s₂ : Int) - Q c (K i) s₁ - Q c (K k) s₃) := by
  simp only [delta]
  rw [cnt_lift c i s₁ (by omega), cnt_lift c j s₂ (by omega), cnt_lift c k s₃ (by omega)]
  push_cast
  simp only [Int.mul_sub, Int.mul_add]
  grind

theorem lift_letters (x s : Nat) (h : s < 85) : K (85 * x + s) = phi (K x) s := K_fix x s h

end KeranenAdditive
