module

public import KeranenAdditive.Kernel.Bridge

@[expose] public section

/-!
# Explicit witnesses

`KN` and `cntP` compute `K` and the letter counts digit by digit; a passing `tripleOK` is a
realisation in `K`.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KeranenAdditive.Kern
open KeranenAdditive V4

theorem KN_eq : ∀ (f n : Nat), n < 85 ^ f → KN f n = K n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by simp at hn; omega
            subst this; simp [KN, K]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [KN, K]
    · simp only [KN, h0, if_false]
      have hlt : n / 85 < 85 ^ f := by rw [Nat.pow_succ] at hn; omega
      rw [ih _ hlt, phN_eq (Nat.mod_lt _ (by decide))]
      have e : n = 85 * (n / 85) + n % 85 := by omega
      conv => rhs; rw [e]
      rw [K_fix _ _ (Nat.mod_lt _ (by decide))]

theorem cnt_le_self (c n : Nat) : cnt c n ≤ n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih => simp only [cnt]; split <;> omega

theorem unpack4 (a0 a1 a2 a3 : Nat) (h0 : a0 < 2 ^ 24) (h1 : a1 < 2 ^ 24) (h2 : a2 < 2 ^ 24) :
    (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) % 2 ^ 24 = a0 ∧
    (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) / 2 ^ 24 % 2 ^ 24 = a1 ∧
    (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) / 2 ^ 48 % 2 ^ 24 = a2 ∧
    (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) / 2 ^ 72 = a3 := by
  have k : 0 < 2 ^ 24 := Nat.two_pow_pos 24
  have e1 : (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) / 2 ^ 24 = a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3) := by
    rw [Nat.add_mul_div_left _ _ k, Nat.div_eq_of_lt h0, Nat.zero_add]
  have e2 : (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) / 2 ^ 48 = a2 + 2 ^ 24 * a3 := by
    rw [show (2 : Nat) ^ 48 = 2 ^ 24 * 2 ^ 24 from by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul, e1,
      Nat.add_mul_div_left _ _ k, Nat.div_eq_of_lt h1, Nat.zero_add]
  have e3 : (a0 + 2 ^ 24 * (a1 + 2 ^ 24 * (a2 + 2 ^ 24 * a3))) / 2 ^ 72 = a3 := by
    rw [show (2 : Nat) ^ 72 = 2 ^ 48 * 2 ^ 24 from by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul, e2,
      Nat.add_mul_div_left _ _ k, Nat.div_eq_of_lt h2, Nat.zero_add]
  refine ⟨?_, ?_, ?_, e3⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

/-- The packed counts. -/
def pack4 (n : Nat) : Nat := cnt 0 n + 2 ^ 24 * (cnt 1 n + 2 ^ 24 * (cnt 2 n + 2 ^ 24 * cnt 3 n))

theorem cntP_eq : ∀ (f n : Nat), n < 85 ^ f → n < 2 ^ 24 → cntP f n = pack4 n := by
  intro f
  induction f with
  | zero => intro n hn _; have : n = 0 := by simp at hn; omega
            subst this; simp [cntP, pack4, cnt]
  | succ f ih =>
    intro n hn hn24
    by_cases h0 : n = 0
    · subst h0; simp [cntP, pack4, cnt]
    · simp only [cntP, h0, if_false, force_eq]
      have hlt : n / 85 < 85 ^ f := by rw [Nat.pow_succ] at hn; omega
      rw [ih _ hlt (by omega), KN_eq _ _ hlt]
      have hK := K_lt (n / 85)
      have hr : n % 85 < 86 := by omega
      rw [qN_eq hK hr (by decide), qN_eq hK hr (by decide), qN_eq hK hr (by decide), qN_eq hK hr (by decide)]
      have e : n = 85 * (n / 85) + n % 85 := by omega
      have c0 := cnt_lift 0 (n / 85) (n % 85) (by omega)
      have c1 := cnt_lift 1 (n / 85) (n % 85) (by omega)
      have c2 := cnt_lift 2 (n / 85) (n % 85) (by omega)
      have c3 := cnt_lift 3 (n / 85) (n % 85) (by omega)
      rw [← e] at c0 c1 c2 c3
      obtain ⟨h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32, h03, h13, h23, h33⟩ := M_values
      rw [h00, h01, h02, h03] at c0; rw [h10, h11, h12, h13] at c1
      rw [h20, h21, h22, h23] at c2; rw [h30, h31, h32, h33] at c3
      have b0 := cnt_le_self 0 (n / 85); have b1 := cnt_le_self 1 (n / 85)
      have b2 := cnt_le_self 2 (n / 85); have b3 := cnt_le_self 3 (n / 85)
      have d0 := cnt_le_self 0 n; have d1 := cnt_le_self 1 n
      have d2 := cnt_le_self 2 n; have d3 := cnt_le_self 3 n
      have hn' : n < 16777216 := by simpa using hn24
      simp only [pack4]
      generalize cnt 0 (n / 85) = a0 at *; generalize cnt 1 (n / 85) = a1 at *
      generalize cnt 2 (n / 85) = a2 at *; generalize cnt 3 (n / 85) = a3 at *
      generalize Q 0 (K (n / 85)) (n % 85) = q0 at *; generalize Q 1 (K (n / 85)) (n % 85) = q1 at *
      generalize Q 2 (K (n / 85)) (n % 85) = q2 at *; generalize Q 3 (K (n / 85)) (n % 85) = q3 at *
      have ba0 : a0 < 16777216 := by omega
      have ba1 : a1 < 16777216 := by omega
      have ba2 : a2 < 16777216 := by omega
      have ba3 : a3 < 16777216 := by omega
      obtain ⟨x0, x1, x2, x3⟩ := unpack4 a0 a1 a2 a3 (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
      rw [x0, x1, x2, x3, c0, c1, c2, c3]

theorem cP_pack4 (n c : Nat) (hn : n < 2 ^ 24) (hc : c < 4) : cP (pack4 n) c = cnt c n := by
  have d0 := cnt_le_self 0 n; have d1 := cnt_le_self 1 n
  have d2 := cnt_le_self 2 n; have d3 := cnt_le_self 3 n
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  obtain ⟨x0, x1, x2, x3⟩ := unpack4 (cnt 0 n) (cnt 1 n) (cnt 2 n) (cnt 3 n) (by omega) (by omega) (by omega)
  rcases this with rfl | rfl | rfl | rfl <;> simp only [cP, pack4] <;> simp [x0, x1, x2, x3]

/-- A passing explicit witness is a realisation. -/
theorem tripleOK_spec {V0 V1 V2 V3 κ i j k : Nat} (h : tripleOK V0 V1 V2 V3 κ i j k = true) :
    RealV (vOf V0 V1 V2 V3) κ := by
  simp only [tripleOK, force_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hij, hjk⟩, hk⟩, e0⟩, e1⟩, e2⟩, e3⟩, hctx⟩ := h
  have h5 : (2 : Nat) ^ 24 ≤ 85 ^ 5 := by decide
  rw [cntP_eq 5 i (by omega) (by omega), cntP_eq 5 j (by omega) (by omega),
    cntP_eq 5 k (by omega) (by omega)] at e0 e1 e2 e3
  rw [cP_pack4 _ _ (by omega) (by decide)] at e0 e1 e2 e3
  rw [cP_pack4 _ _ (by omega) (by decide), cP_pack4 _ _ (by omega) (by decide)] at e0 e1 e2 e3
  rw [KN_eq 5 i (by omega), KN_eq 5 j (by omega), KN_eq 5 k (by omega)] at hctx
  refine ⟨i, j, k, hij, hjk, ?_, hctx⟩
  rw [dV_eq]
  simp only [delta, vOf, V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A passing base record: a lifting step or an explicit witness. -/
theorem baseRecOK_spec {V0 V1 V2 V3 κ rec : Nat} (h : baseRecOK V0 V1 V2 V3 κ rec = true) :
    (∃ desc, liftOK V0 V1 V2 V3 κ desc (norm2N V0 V1 V2 V3) = true) ∨ RealV (vOf V0 V1 V2 V3) κ := by
  simp only [baseRecOK] at h
  split at h
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr (tripleOK_spec h)

theorem norm2N_eq (V0 V1 V2 V3 : Nat) : ((norm2N V0 V1 V2 V3 : Nat) : Int) = (vOf V0 V1 V2 V3).norm2 := by
  have := absd_sq V0 128; have := absd_sq V1 128; have := absd_sq V2 128; have := absd_sq V3 128
  simp only [norm2N, vOf, V4.norm2]; push_cast at *; omega

theorem clsN_eq (V0 V1 V2 V3 : Nat) : ((clsN V0 V1 V2 V3 : Nat) : Int) = cls (vOf V0 V1 V2 V3) := by
  simp only [clsN, D, fN, cls, vOf, DD]; omega

end KeranenAdditive.Kern
