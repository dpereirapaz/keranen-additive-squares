module

public import KeranenAdditive.Basic
public import KeranenAdditive.Contraction

@[expose] public section

/-!
# Integer-vector semantics and the lifting step

Vectors of `ℤ⁴`, the class map `Z⁴ → Z⁴ / M Z⁴ ≅ Z / 43435`, lifting options, and the lemmas that turn
one realised difference into another (`step`). Nothing here depends on a finite check.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace KeranenAdditive

structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Hashable, Repr, Inhabited

namespace V4
def add (x y : V4) : V4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : V4) : V4 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def smul (k : Int) (x : V4) : V4 := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩
def sum (x : V4) : Int := x.a + x.b + x.c + x.d
def norm2 (x : V4) : Int := x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d
def ofList : List Int → V4
  | [a, b, c, d] => ⟨a, b, c, d⟩
  | _ => ⟨0, 0, 0, 0⟩
/-- M · x (M as in `M_values`). -/
def mulM (x : V4) : V4 :=
  ⟨19 * x.a + 18 * x.b + 27 * x.c + 21 * x.d, 21 * x.a + 19 * x.b + 18 * x.c + 27 * x.d,
   27 * x.a + 21 * x.b + 19 * x.c + 18 * x.d, 18 * x.a + 27 * x.b + 21 * x.c + 19 * x.d⟩
/-- adj(M) · x, with M · adj(M) = 43435 · I. -/
def mulAdj (x : V4) : V4 :=
  ⟨-701 * x.a - 531 * x.b + 4059 * x.c - 2316 * x.d, -2316 * x.a - 701 * x.b - 531 * x.c + 4059 * x.d,
   4059 * x.a - 2316 * x.b - 701 * x.c - 531 * x.d, -531 * x.a + 4059 * x.b - 2316 * x.c - 701 * x.d⟩
end V4

open V4

def DD : Int := 43435

/-- The class functional f(v) mod D (f = last row of adj(M)). -/
def cls (v : V4) : Int := (-531 * v.a + 4059 * v.b - 2316 * v.c - 701 * v.d) % DD

/-- Letter-count vector of the first r letters of φ(x). -/
def Qv (x r : Nat) : V4 := ⟨Q 0 x r, Q 1 x r, Q 2 x r, Q 3 x r⟩

def qt (x r : Nat) : V4 := Qv x r

/-- A lifting option: source context (a, b, c), shifts, the correction e, target context and
  D2 = 2 s₂ − s₁ − s₃. -/
structure Opt where
  a : Nat
  b : Nat
  c : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  e : V4
  tgt : Nat
  d2 : Int
deriving Inhabited

def mkOpt (a b c s1 s2 s3 : Nat) : Opt :=
  let e := (V4.smul 2 (qt b s2)).sub ((qt a s1).add (qt c s3))
  { a, b, c, s1, s2, s3, e, tgt := phi a s1 * 16 + phi b s2 * 4 + phi c s3,
    d2 := 2 * (s2 : Int) - s1 - s3 }

/-- The pullback d = adj(v − e)/D. -/
def pull (v e : V4) : V4 :=
  let u := (v.sub e).mulAdj
  ⟨u.a / DD, u.b / DD, u.c / DD, u.d / DD⟩

/-- Letter counts of the first n letters of K, computed through the substitution (log time). -/
def cntV : Nat → V4
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 => (cntV ((n + 1) / 85)).mulM.add (qt (K ((n + 1) / 85)) ((n + 1) % 85))
decreasing_by omega

def dV (i j k : Nat) : V4 := (V4.smul 2 (cntV j)).sub ((cntV i).add (cntV k))

theorem msq (x : Int) : 0 ≤ x * x := by
  have := Int.sq_nonneg x
  have e : x ^ 2 = x * x := by grind
  omega

theorem sqb (a B : Int) (hB : 0 ≤ B) (h : a * a < (B + 1) * (B + 1)) : -B ≤ a ∧ a ≤ B := by
  constructor
  · by_cases hc : -B ≤ a
    · exact hc
    · exfalso
      have : (B + 1) * (B + 1) ≤ (-a) * (-a) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have e : (-a) * (-a) = a * a := by grind
      omega
  · by_cases hc : a ≤ B
    · exact hc
    · exfalso
      have : (B + 1) * (B + 1) ≤ a * a := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega

theorem V4.ext' {x y : V4} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) (h4 : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

/-! ### Table facts -/

theorem qt_eq (x r : Nat) (_hx : x < 4) (_hr : r < 86) : qt x r = Qv x r := rfl

theorem Q_sum (x r : Nat) : Q 0 x r + Q 1 x r + Q 2 x r + Q 3 x r = r := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    simp only [Q]
    have h : phi x r < 4 := Nat.mod_lt _ (by decide)
    have : phi x r = 0 ∨ phi x r = 1 ∨ phi x r = 2 ∨ phi x r = 3 := by omega
    rcases this with h' | h' | h' | h' <;> simp [h'] <;> omega

theorem qt_sum (x r : Nat) (_hx : x < 4) (_hr : r < 86) : (qt x r).sum = r := by
  have := Q_sum x r
  simp only [qt, Qv, V4.sum]; omega

theorem qt_zero (x : Nat) (_hx : x < 4) : qt x 0 = ⟨0, 0, 0, 0⟩ := by simp [qt, Qv, Q]

/-! ### Fast counts -/

theorem cntV_lift (i s : Nat) (hs : s < 85) :
    cntV (85 * i + s) = (cntV i).mulM.add (qt (K i) s) := by
  cases h : 85 * i + s with
  | zero =>
    have hi : i = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hi; subst hs0
    rw [qt_zero _ (K_lt 0)]
    simp [cntV, V4.mulM, V4.add]
  | succ n =>
    rw [cntV]
    have h1 : (n + 1) / 85 = i := by omega
    have h2 : (n + 1) % 85 = s := by omega
    rw [h1, h2]

theorem mulM_sum (x : V4) : x.mulM.sum = 85 * x.sum := by
  simp only [V4.mulM, V4.sum]; omega

theorem cntV_sum (n : Nat) : (cntV n).sum = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [cntV, V4.sum]
    | succ m =>
      have e : m + 1 = 85 * ((m + 1) / 85) + (m + 1) % 85 := by omega
      have hl := cntV_lift ((m + 1) / 85) ((m + 1) % 85) (by omega)
      rw [← e] at hl
      rw [hl]
      have h1 := ih ((m + 1) / 85) (by omega)
      have h2 := qt_sum (K ((m + 1) / 85)) ((m + 1) % 85) (K_lt _) (by omega)
      have h3 := mulM_sum (cntV ((m + 1) / 85))
      simp only [V4.add, V4.sum] at *
      omega

theorem cntV_eq (n : Nat) : cntV n = ⟨cnt 0 n, cnt 1 n, cnt 2 n, cnt 3 n⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [cntV, cnt]
    | succ m =>
      have e : m + 1 = 85 * ((m + 1) / 85) + (m + 1) % 85 := by omega
      have hl := cntV_lift ((m + 1) / 85) ((m + 1) % 85) (by omega)
      rw [← e] at hl
      rw [hl, ih _ (by omega), qt_eq _ _ (K_lt _) (by omega)]
      have c0 := cnt_lift 0 ((m + 1) / 85) ((m + 1) % 85) (by omega)
      have c1 := cnt_lift 1 ((m + 1) / 85) ((m + 1) % 85) (by omega)
      have c2 := cnt_lift 2 ((m + 1) / 85) ((m + 1) % 85) (by omega)
      have c3 := cnt_lift 3 ((m + 1) / 85) ((m + 1) % 85) (by omega)
      rw [← e] at c0 c1 c2 c3
      obtain ⟨h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32, h03, h13, h23, h33⟩ :=
        M_values
      rw [h00, h01, h02, h03] at c0; rw [h10, h11, h12, h13] at c1
      rw [h20, h21, h22, h23] at c2; rw [h30, h31, h32, h33] at c3
      simp only [V4.mulM, V4.add, Qv, V4.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem dV_eq (i j k : Nat) :
    dV i j k = ⟨delta 0 i j k, delta 1 i j k, delta 2 i j k, delta 3 i j k⟩ := by
  simp only [dV, cntV_eq, V4.smul, V4.sub, V4.add, delta, V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem dV_sum (i j k : Nat) : (dV i j k).sum = 2 * (j : Int) - i - k := by
  have hi := cntV_sum i; have hj := cntV_sum j; have hk := cntV_sum k
  simp only [dV, V4.smul, V4.sub, V4.add, V4.sum] at *
  omega

/-- Lifting lemma in vector form. -/
theorem dV_lift (i j k s1 s2 s3 : Nat) (h1 : s1 < 85) (h2 : s2 < 85) (h3 : s3 < 85) :
    dV (85 * i + s1) (85 * j + s2) (85 * k + s3) =
      (dV i j k).mulM.add ((V4.smul 2 (qt (K j) s2)).sub ((qt (K i) s1).add (qt (K k) s3))) := by
  simp only [dV, cntV_lift _ _ h1, cntV_lift _ _ h2, cntV_lift _ _ h3]
  generalize cntV i = x; generalize cntV j = y; generalize cntV k = z
  generalize qt (K i) s1 = p; generalize qt (K j) s2 = q; generalize qt (K k) s3 = r
  simp only [V4.mulM, V4.add, V4.sub, V4.smul, V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ### Realisation and the lifting step -/

/-- v is realised with cut letters κ: positions i < j < k of K with 2C(j) − C(i) − C(k) = v and
  (K i, K j, K k) encoded as κ. -/
def RealV (v : V4) (κ : Nat) : Prop :=
  ∃ i j k : Nat, i < j ∧ j < k ∧ dV i j k = v ∧ K i * 16 + K j * 4 + K k = κ

theorem pull_mul (v e : V4) (h : cls (v.sub e) = 0) : (pull v e).mulM = v.sub e := by
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨a', b', c', d'⟩ := e
  simp only [cls, pull, V4.sub, V4.mulAdj, V4.mulM, DD, V4.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem adj_mulM (x : V4) : x.mulM.mulAdj = V4.smul 43435 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [V4.mulM, V4.mulAdj, V4.smul, V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mulM_inj {x y : V4} (h : x.mulM = y.mulM) : x = y := by
  have hx := adj_mulM x; have hy := adj_mulM y
  rw [h] at hx; rw [hx] at hy
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  simp only [V4.smul, V4.mk.injEq] at hy
  obtain ⟨h1, h2, h3, h4⟩ := hy
  simp only [V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- An option is good for the target vector `v` and target context `κ`. -/
structure Good (v : V4) (κ : Nat) (o : Opt) : Prop where
  hs1 : o.s1 < 85
  hs2 : o.s2 < 85
  hs3 : o.s3 < 85
  ha : o.a < 4
  hb : o.b < 4
  hc : o.c < 4
  he : o.e = (V4.smul 2 (qt o.b o.s2)).sub ((qt o.a o.s1).add (qt o.c o.s3))
  htgt : phi o.a o.s1 * 16 + phi o.b o.s2 * 4 + phi o.c o.s3 = κ
  hd2 : o.d2 = 2 * (o.s2 : Int) - o.s1 - o.s3
  hsum : v.sum - o.d2 = -85 ∨ v.sum - o.d2 = 0 ∨ v.sum - o.d2 = 85
  hcls : cls (v.sub o.e) = 0

theorem e_sum {v : V4} {κ : Nat} {o : Opt} (g : Good v κ o) : o.e.sum = o.d2 := by
  have h1 := qt_sum o.a o.s1 g.ha (by have := g.hs1; omega)
  have h2 := qt_sum o.b o.s2 g.hb (by have := g.hs2; omega)
  have h3 := qt_sum o.c o.s3 g.hc (by have := g.hs3; omega)
  rw [g.he, g.hd2]
  simp only [V4.smul, V4.sub, V4.add, V4.sum] at *
  omega

/-- Sum of the pulled-back vector lies in {−1, 0, 1}. -/
theorem pull_sum {v : V4} {κ : Nat} {o : Opt} (g : Good v κ o) :
    (pull v o.e).sum = -1 ∨ (pull v o.e).sum = 0 ∨ (pull v o.e).sum = 1 := by
  have hm := pull_mul v o.e g.hcls
  have hs := mulM_sum (pull v o.e)
  have he := e_sum g
  have hsum := g.hsum
  rw [hm] at hs
  simp only [V4.sub, V4.sum] at *
  omega

/-- **One lifting step.** -/
theorem step {v : V4} {κ : Nat} {o : Opt} (g : Good v κ o)
    (hd : RealV (pull v o.e) (o.a * 16 + o.b * 4 + o.c)) : RealV v κ := by
  obtain ⟨i, j, k, hij, hjk, hdv, hctx⟩ := hd
  have ki := K_lt i; have kj := K_lt j; have kk := K_lt k
  have ga := g.ha; have gb := g.hb; have gc := g.hc
  have hKi : K i = o.a := by omega
  have hKj : K j = o.b := by omega
  have hKk : K k = o.c := by omega
  refine ⟨85 * i + o.s1, 85 * j + o.s2, 85 * k + o.s3, ?_, ?_, ?_, ?_⟩
  · have := g.hs1; omega
  · have := g.hs2; omega
  · rw [dV_lift _ _ _ _ _ _ g.hs1 g.hs2 g.hs3, hKi, hKj, hKk, ← g.he, hdv, pull_mul v o.e g.hcls]
    obtain ⟨a, b, c, d⟩ := v
    simp only [V4.add, V4.sub, V4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rw [K_fix i _ g.hs1, K_fix j _ g.hs2, K_fix k _ g.hs3, hKi, hKj, hKk]
    exact g.htgt

/-! ### Norm facts -/

theorem pow2 (x : Int) : x ^ 2 = x * x := by grind

theorem coords {v : V4} {B : Int} (hB : 0 ≤ B) (h : v.norm2 < (B + 1) * (B + 1)) :
    (-B ≤ v.a ∧ v.a ≤ B) ∧ (-B ≤ v.b ∧ v.b ≤ B) ∧ (-B ≤ v.c ∧ v.c ≤ B) ∧ (-B ≤ v.d ∧ v.d ≤ B) := by
  have ha := msq v.a; have hb := msq v.b; have hc := msq v.c; have hd := msq v.d
  simp only [V4.norm2] at h
  exact ⟨sqb _ _ hB (by omega), sqb _ _ hB (by omega), sqb _ _ hB (by omega), sqb _ _ hB (by omega)⟩

theorem norm2_nonneg (v : V4) : 0 ≤ v.norm2 := by
  have ha := msq v.a; have hb := msq v.b; have hc := msq v.c; have hd := msq v.d
  simp only [V4.norm2]; omega

theorem norm2_zero {v : V4} (h : v.norm2 = 0) : v = ⟨0, 0, 0, 0⟩ := by
  have := coords (B := 0) (by omega) (by omega : v.norm2 < (0 + 1) * (0 + 1))
  apply V4.ext' <;> simp <;> omega

theorem contr (d : V4) : 49 * d.norm2 ≤ d.mulM.norm2 := by
  have h := contraction d.a d.b d.c d.d
  simp only [Mv, pow2] at h
  simp only [V4.norm2, V4.mulM]
  exact h

theorem sub_norm (v e : V4) : (v.sub e).norm2 ≤ 2 * v.norm2 + 2 * e.norm2 := by
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨a', b', c', d'⟩ := e
  have h1 := msq (a + a'); have h2 := msq (b + b'); have h3 := msq (c + c'); have h4 := msq (d + d')
  simp only [V4.norm2, V4.sub]
  grind

theorem mulM_add (x y : V4) : (x.add y).mulM = x.mulM.add y.mulM := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  simp only [V4.mulM, V4.add, V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem cls_add (x y : V4) : cls (x.add y) = (cls x + cls y) % DD := by
  simp only [cls, V4.add, DD]; omega

theorem cls_range (v : V4) : 0 ≤ cls v ∧ cls v < 43435 := by
  simp only [cls, DD]; omega

theorem cls_sub_same {v w : V4} (h : cls w = cls v) : cls (v.sub w) = 0 := by
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨a', b', c', d'⟩ := w
  simp only [cls, V4.sub, DD] at *; omega

theorem sum_zero_cls {t : V4} (h : t.sum = 0) : cls t % 85 = 0 := by
  obtain ⟨a, b, c, d⟩ := t
  simp only [cls, DD, V4.sum] at *; omega

theorem add_sub_split (v w e : V4) : (w.sub e).add (v.sub w) = v.sub e := by
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨a', b', c', d'⟩ := w; obtain ⟨x, y, z, t⟩ := e
  simp only [V4.sub, V4.add, V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem eq_of_sub_zero {v e : V4} (h : (⟨0, 0, 0, 0⟩ : V4).mulM = v.sub e) : v = e := by
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨x, y, z, t⟩ := e
  simp only [V4.mulM, V4.sub, V4.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem cls_sub_shift {v w e : V4} (h1 : cls (w.sub e) = 0) (h2 : cls w = cls v) :
    cls (v.sub e) = 0 := by
  rw [← add_sub_split v w e, cls_add, h1, cls_sub_same h2]; decide

/-! ### The induction -/

theorem pull_zero {v : V4} {κ : Nat} {o : Opt} (g : Good v κ o) (h : pull v o.e = ⟨0, 0, 0, 0⟩) :
    v = o.e ∧ v.sum = o.d2 := by
  have hm := pull_mul v o.e g.hcls
  rw [h] at hm
  have hv := eq_of_sub_zero hm
  refine ⟨hv, ?_⟩
  rw [hv]; exact e_sum g


end KeranenAdditive
