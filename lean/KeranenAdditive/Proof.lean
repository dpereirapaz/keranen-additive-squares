module

public import KeranenAdditive.Facts
public import KeranenAdditive.Contraction
public import KeranenAdditive.Statement

@[expose] public section

/-
  Soundness: the finite checks (Facts) imply Theorem 1.
-/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace KeranenAdditive
open V4

attribute [local irreducible] classData maskMap maskOf buckets allOpts baseStr baseWit Qtab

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

theorem qt_eq (x r : Nat) (hx : x < 4) (hr : r < 86) : qt x r = Qv x r := by
  have h := qtOK_t
  simp only [qtOK, List.all_eq_true, List.mem_range] at h
  exact beq_iff_eq.mp (h x hx r hr)

theorem qt_sum (x r : Nat) (hx : x < 4) (hr : r < 86) : (qt x r).sum = r := by
  have h := qtSumOK_t
  simp only [qtSumOK, List.all_eq_true, List.mem_range] at h
  exact beq_iff_eq.mp (h x hx r hr)

theorem qt_zero (x : Nat) (hx : x < 4) : qt x 0 = ⟨0, 0, 0, 0⟩ := by
  rw [qt_eq x 0 hx (by omega)]; simp [Qv, Q]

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

/-- What `optGood` says, unpacked. -/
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

theorem contains3 (x : Int) (h : [(-85 : Int), 0, 85].contains x = true) :
    x = -85 ∨ x = 0 ∨ x = 85 := by
  simp only [List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_eq_true, beq_iff_eq,
    Bool.or_false] at h
  omega

theorem good_of {v : V4} {κ : Nat} {o : Opt} (h : optGood v κ o = true) : Good v κ o := by
  unfold optGood at h
  repeat rw [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4,
    of_decide_eq_true h5, of_decide_eq_true h6, of_decide_eq_true h7, beq_iff_eq.mp h8,
    beq_iff_eq.mp h9, contains3 _ h10, beq_iff_eq.mp h11⟩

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

/-! ### The correction bound -/

theorem admissible_of (x : Int) (h : x = -86 ∨ x = -85 ∨ x = -84 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 84 ∨
    x = 85 ∨ x = 86) : admissibleD2 x = true := by
  rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem corr {v : V4} {κ : Nat} {o : Opt} (g : Good v κ o)
    (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) : o.e.norm2 ≤ 2318 := by
  have h := corrOK_t
  simp only [corrOK, List.all_eq_true, List.mem_range] at h
  have h' := h o.a g.ha o.b g.hb o.c g.hc o.s1 g.hs1 o.s2 g.hs2 o.s3 g.hs3
  have hadm : admissibleD2 (2 * (o.s2 : Int) - o.s1 - o.s3) = true := by
    apply admissible_of
    have := g.hsum; have := g.hd2; omega
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h'
  rcases h' with h' | h'
  · exact Bool.noConfusion (hadm.symm.trans h')
  · rw [g.he]; simpa using h'

/-! ### Unpacking the class table -/

theorem entry_of_inF {r : Int} {κ : Nat} (h : inF r κ = true) (h0 : 0 ≤ r) (h1 : r < 43435) :
    ∃ rN : Nat, ∃ mask : UInt64, ∃ repL : List Int, (rN, mask, repL) ∈ classData ∧ (rN : Int) = r ∧
      (mask >>> κ.toUInt64) &&& 1 = 1 ∧ cls (V4.ofList repL) = r ∧
      ((V4.ofList repL).sum = -1 ∨ (V4.ofList repL).sum = 0 ∨ (V4.ofList repL).sum = 1) := by
  have hc := classDataOK_t
  unfold classDataOK at hc
  rw [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at hc
  obtain ⟨hA, hB⟩ := hc
  unfold inF at h
  have hbit : (maskOf r >>> κ.toUInt64) &&& 1 = 1 := beq_iff_eq.mp h
  have hnz : (maskOf r == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h0'
    rw [h0'] at hbit
    simp at hbit
  have hr : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg h0
  have hb := hB r.toNat (List.mem_range.mpr (by omega))
  rw [hr, hnz, Bool.false_or, Array.any_eq_true'] at hb
  obtain ⟨⟨rN, mask, repL⟩, hmem, he⟩ := hb
  have he' : rN = r.toNat := beq_iff_eq.mp he
  have ha := hA _ hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨_, hcl⟩, hsum⟩, hmask⟩ := ha
  have hrN : (rN : Int) = r := by rw [he', hr]
  rw [hrN] at hmask
  refine ⟨rN, mask, repL, hmem, hrN, ?_, by rw [hcl, hrN], ?_⟩
  · rw [← hmask]; exact hbit
  · simpa [List.contains_eq_any_beq] using hsum

/-! ### Middle range -/

theorem middle_ext {v : V4} (h1 : 100 ≤ v.norm2) (h2 : v.norm2 ≤ 2500)
    (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) {κ : Nat} (hκ : κ < 64) (hF : inF (cls v) κ = true) :
    ∃ o : Opt, goodStep v κ o = true := by
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, _⟩ := coords (v := v) (B := 50) (by omega) (by omega)
  have hv : mkV (v.a + 50).toNat (v.b + 50).toNat (v.c + 50).toNat (v.sum + 1).toNat 50 = v := by
    simp only [mkV, V4.sum] at *
    apply V4.ext' <;> simp <;> omega
  have h := middleOK_t
  simp only [middleOK, List.all_eq_true, List.mem_range] at h
  have h' := h (v.a + 50).toNat (by omega) (v.b + 50).toNat (by omega) (v.c + 50).toNat (by omega)
    (v.sum + 1).toNat (by rcases hs with hs | hs | hs <;> omega)
  rw [hv] at h'
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.all_eq_true, List.mem_range] at h'
  rcases h' with h' | h'
  · omega
  · rcases h' κ hκ with h'' | h''
    · rw [hF] at h''; simp at h''
    · simp only [Array.any_eq_true] at h''
      obtain ⟨i, _, hi⟩ := h''
      exact ⟨_, hi⟩

/-! ### Base -/

theorem base_ext {v : V4} (hn : v.norm2 < 100) (hne : v ≠ ⟨0, 0, 0, 0⟩)
    (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) {κ : Nat} (hκ : κ < 64) (hF : inF (cls v) κ = true) :
    RealV v κ := by
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, _⟩ := coords (v := v) (B := 9) (by omega) (by omega)
  have hv : mkV (v.a + 9).toNat (v.b + 9).toNat (v.c + 9).toNat (v.sum + 1).toNat 9 = v := by
    simp only [mkV, V4.sum] at *
    apply V4.ext' <;> simp <;> omega
  have hmem : (v, κ) ∈ baseReq := by
    simp only [baseReq, List.mem_flatMap, List.mem_range]
    refine ⟨_, (by omega : (v.a + 9).toNat < 19), _, (by omega : (v.b + 9).toNat < 19), _,
      (by omega : (v.c + 9).toNat < 19), _, (by rcases hs with hs | hs | hs <;> omega :
        (v.sum + 1).toNat < 3), ?_⟩
    rw [hv]
    have hc : (decide (v.norm2 < 100) && !(v == ⟨0, 0, 0, 0⟩)) = true := by
      simp [hn, hne]
    rw [if_pos hc]
    simp only [List.mem_filterMap, List.mem_range]
    exact ⟨κ, hκ, by simp [hF]⟩
  have hb := baseOK_t
  simp only [baseOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hb
  obtain ⟨hlen, hall⟩ := hb
  obtain ⟨n, hn', hget⟩ := List.mem_iff_getElem.mp hmem
  have hz : n < (baseReq.zip baseWit).length := by simp [List.length_zip, hlen] at hn' ⊢; omega
  have hp := hall _ (List.getElem_mem hz)
  rw [List.getElem_zip] at hp
  simp only [hget] at hp
  generalize baseWit[n] = w at hp
  obtain ⟨i, j, k⟩ := w
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨hij, hjk⟩, hd⟩, hctx⟩ := hp
  exact ⟨i, j, k, hij, hjk, hd, hctx⟩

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

/-! ### Closure range -/

theorem closure_ext {v : V4} (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) {κ : Nat} (hκ : κ < 64)
    (hF : inF (cls v) κ = true) :
    ∃ o : Opt, Good v κ o ∧ inF (cls (pull v o.e)) (o.a * 16 + o.b * 4 + o.c) = true := by
  obtain ⟨r0, r1⟩ := cls_range v
  obtain ⟨rN, mask, repL, hmem, hrN, hbit, hcl, hsr⟩ := entry_of_inF hF r0 r1
  generalize hvr : V4.ofList repL = vr at hcl hsr
  have hct : cls (v.sub vr) = 0 := cls_sub_same hcl
  have hmt := pull_mul v vr hct
  have hts : (pull v vr).sum = 0 ∧ v.sum = vr.sum := by
    have h3 := mulM_sum (pull v vr); rw [hmt] at h3
    have h4 : (v.sub vr).sum = v.sum - vr.sum := by simp only [V4.sub, V4.sum]; omega
    rw [h4] at h3
    omega
  have h85 : cls (pull v vr) % 85 = 0 := sum_zero_cls hts.1
  obtain ⟨t0, t1⟩ := cls_range (pull v vr)
  have hk : (cls (pull v vr)).toNat / 85 < 511 := by omega
  have hk' : 85 * (((cls (pull v vr)).toNat / 85 : Nat) : Int) = cls (pull v vr) := by omega
  have hc := closureOK_t
  unfold closureOK at hc
  rw [Array.all_eq_true_iff_forall_mem] at hc
  have hc' := hc _ hmem
  dsimp only at hc'
  rw [hvr, List.all_eq_true] at hc'
  have hκ' := hc' κ (List.mem_range.mpr hκ)
  rw [hbit, if_neg (by decide), List.all_eq_true] at hκ'
  have hany := hκ' _ (List.mem_range.mpr hk)
  rw [Array.any_eq_true'] at hany
  obtain ⟨⟨src, h0⟩, hmem2, hin⟩ := hany
  rw [Array.mem_map] at hmem2
  obtain ⟨o, ho, heq⟩ := hmem2
  rw [Array.mem_filter] at ho
  obtain ⟨_, hgood⟩ := ho
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have g := good_of hgood
  have hcls' : cls (v.sub o.e) = 0 := cls_sub_shift g.hcls hcl
  have g' : Good v κ o :=
    { g with hsum := by rw [hts.2]; exact g.hsum, hcls := hcls' }
  have hp : pull v o.e = (pull vr o.e).add (pull v vr) := by
    apply mulM_inj
    rw [mulM_add, pull_mul v o.e hcls', pull_mul vr o.e g.hcls, hmt, add_sub_split]
  refine ⟨o, g', ?_⟩
  rw [hp, cls_add, ← hk']
  exact hin

/-! ### The induction -/

theorem pull_zero {v : V4} {κ : Nat} {o : Opt} (g : Good v κ o) (h : pull v o.e = ⟨0, 0, 0, 0⟩) :
    v = o.e ∧ v.sum = o.d2 := by
  have hm := pull_mul v o.e g.hcls
  rw [h] at hm
  have hv := eq_of_sub_zero hm
  refine ⟨hv, ?_⟩
  rw [hv]; exact e_sum g

theorem realised (n : Nat) : ∀ v : V4, v.norm2 = n → v ≠ ⟨0, 0, 0, 0⟩ →
    (v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) → ∀ κ : Nat, κ < 64 → inF (cls v) κ = true → RealV v κ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro v hn hne hs κ hκ hF
  by_cases h1 : v.norm2 < 100
  · exact base_ext h1 hne hs hκ hF
  -- some option o with: Good, d := pull v o.e nonzero, ‖d‖² < ‖v‖², κ(src) ∈ F(class d)
  have key : ∃ o : Opt, Good v κ o ∧ pull v o.e ≠ ⟨0, 0, 0, 0⟩ ∧ (pull v o.e).norm2 < v.norm2 ∧
      inF (cls (pull v o.e)) (o.a * 16 + o.b * 4 + o.c) = true := by
    by_cases h2 : v.norm2 ≤ 2500
    · obtain ⟨o, ho⟩ := middle_ext (by omega) h2 hs hκ hF
      unfold goodStep at ho
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne, decide_eq_true_eq] at ho
      obtain ⟨⟨⟨hg, hne'⟩, hlt⟩, hin⟩ := ho
      have g := good_of hg
      refine ⟨o, g, ?_, hlt, hin⟩
      intro hz
      obtain ⟨hv, hvs⟩ := pull_zero g hz
      rcases hne' with h | h
      · exact h (by omega)
      · exact h hv.symm
    · obtain ⟨o, g, hin⟩ := closure_ext hs hκ hF
      have hc := corr g hs
      have h49 := contr (pull v o.e)
      rw [pull_mul v o.e g.hcls] at h49
      have hsn := sub_norm v o.e
      refine ⟨o, g, ?_, by omega, hin⟩
      intro hz
      obtain ⟨hv, _⟩ := pull_zero g hz
      rw [hv] at h2
      omega
  obtain ⟨o, g, hdz, hlt, hin⟩ := key
  apply step g
  have hd0 := norm2_nonneg (pull v o.e)
  have ga := g.ha; have gb := g.hb; have gc := g.hc
  exact ih (pull v o.e).norm2.toNat (by omega) (pull v o.e) (by omega) hdz (pull_sum g) _
    (by omega) hin

/-- **Theorem 1 (vector form).** Every nonzero zero-sum integer vector is 2C(i+m) − C(i) − C(i+2m)
  for some i and m ≥ 1. -/
theorem every_differenceV (v : V4) (hs : v.sum = 0) (hne : v ≠ ⟨0, 0, 0, 0⟩) :
    ∃ i m : Nat, 0 < m ∧ dV i (i + m) (i + 2 * m) = v := by
  obtain ⟨r0, r1⟩ := cls_range v
  have h85 : cls v % 85 = 0 := by
    obtain ⟨a, b, c, d⟩ := v
    simp only [cls, DD, V4.sum] at *; omega
  have hk : (cls v).toNat / 85 < 511 := by omega
  have hk' : 85 * ((((cls v).toNat / 85) : Nat) : Int) = cls v := by omega
  have hn := nonemptyOK_t
  unfold nonemptyOK at hn
  rw [List.all_eq_true] at hn
  have h := hn _ (List.mem_range.mpr hk)
  rw [List.any_eq_true] at h
  obtain ⟨κ, hκ, hin⟩ := h
  rw [hk'] at hin
  have hr := realised v.norm2.toNat v (by have := norm2_nonneg v; omega) hne (by omega) κ
    (List.mem_range.mp hκ) hin
  obtain ⟨i, j, k, hij, hjk, hd, _⟩ := hr
  have hsum := dV_sum i j k
  rw [hd, hs] at hsum
  refine ⟨i, j - i, by omega, ?_⟩
  have e1 : i + (j - i) = j := by omega
  have e2 : i + 2 * (j - i) = k := by omega
  rw [e1, e2]; exact hd

end KeranenAdditive
