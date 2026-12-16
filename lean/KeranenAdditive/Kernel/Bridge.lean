module

public import KeranenAdditive.Kernel.Check
public import KeranenAdditive.Sem

@[expose] public section

/-!
# From the `Nat` checkers to the integer semantics

What a passing option check (`evalP`, `liftOK`) says about the vectors of `ℤ⁴`: the option is `Good`,
and the pulled-back vector, its class and the correction are the values read from the packed result.
-/

set_option linter.unusedSimpArgs false
namespace KeranenAdditive.Kern
open KeranenAdditive V4

theorem tablesOK_k : tablesOK = true := by decide +kernel

theorem qN_eq {x r c : Nat} (hx : x < 4) (hr : r < 86) (hc : c < 4) : qN x r c = Q c x r := by
  have h := tablesOK_k
  simp only [tablesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h.1 x hx r hr c hc).1

theorem qN_le {x r c : Nat} (hx : x < 4) (hr : r < 86) (hc : c < 4) : qN x r c ≤ 27 := by
  have h := tablesOK_k
  simp only [tablesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h.1 x hx r hr c hc).2

theorem pN_eq {s : Nat} (hs : s < 85) : pN s = pAt s := by
  have h := tablesOK_k
  simp only [tablesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  exact h.2 s hs

theorem phN_eq {a s : Nat} (hs : s < 85) : phN a s = phi a s := by
  simp only [phN, phi, pN_eq hs]

/-! ### Packed results -/

theorem packR_get {ok d0 d1 d2 d3 h src e0 e1 e2 e3 ne risky : Nat} (hok : ok < 2) (h0 : d0 < 256)
    (h1 : d1 < 256) (h2 : d2 < 256) (h3 : d3 < 256) (hh : h < 65536) (hs : src < 64) (he0 : e0 < 128)
    (he1 : e1 < 128) (he2 : e2 < 128) (he3 : e3 < 128) (hne : ne < 16384) (hr : risky < 2) :
    let P := packR ok d0 d1 d2 d3 h src e0 e1 e2 e3 ne risky
    okP P = ok ∧ dP P 0 = d0 ∧ dP P 1 = d1 ∧ dP P 2 = d2 ∧ dP P 3 = d3 ∧ hP P = h ∧ srcP P = src ∧
      eP P 0 = e0 ∧ eP P 1 = e1 ∧ eP P 2 = e2 ∧ eP P 3 = e3 ∧ neP P = ne ∧ riskyP P = risky := by
  simp only [packR, okP, dP, hP, srcP, eP, neP, riskyP]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### What one option check says -/

/-- The correction of an option with prefix counts `A`, `B`, `C`: `e = 2 B − A − C`. -/
def corr (A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 : Nat) : V4 :=
  ⟨2 * (B0 : Int) - A0 - C0, 2 * (B1 : Int) - A1 - C1, 2 * (B2 : Int) - A2 - C2, 2 * (B3 : Int) - A3 - C3⟩

/-- The vector with offset coordinates `V`. -/
def vOf (V0 V1 V2 V3 : Nat) : V4 := ⟨(V0 : Int) - 128, (V1 : Int) - 128, (V2 : Int) - 128, (V3 : Int) - 128⟩

theorem absd_sq (a b : Nat) :
    ((absd a b : Nat) : Int) * ((absd a b : Nat) : Int) = ((a : Int) - b) * ((a : Int) - b) := by
  have h : ((absd a b : Nat) : Int) = (a : Int) - b ∨ ((absd a b : Nat) : Int) = (b : Int) - a := by
    simp only [absd]; omega
  rcases h with h | h <;> rw [h] <;> grind

theorem cls_of_U {V0 V1 V2 V3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 U0 U1 U2 U3 : Nat}
    (h0 : V0 + A0 + C0 + 256 - 2 * B0 = U0) (h1 : V1 + A1 + C1 + 256 - 2 * B1 = U1)
    (h2 : V2 + A2 + C2 + 256 - 2 * B2 = U2) (h3 : V3 + A3 + C3 + 256 - 2 * B3 = U3)
    (b0 : 2 * B0 ≤ 256) (b1 : 2 * B1 ≤ 256) (b2 : 2 * B2 ≤ 256) (b3 : 2 * B3 ≤ 256)
    (hcls : fN U0 U1 U2 U3 % 43435 = 22484) :
    cls ((vOf V0 V1 V2 V3).sub (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3)) = 0 := by
  simp only [cls, V4.sub, vOf, corr, fN, DD] at hcls ⊢; omega

/-- Each row of adj(M) is a multiple of the class functional modulo D. -/
theorem adj_rows (x0 x1 x2 x3 t : Int) (h : -531 * x0 + 4059 * x1 - 2316 * x2 - 701 * x3 = 43435 * t) :
    -701 * x0 - 531 * x1 + 4059 * x2 - 2316 * x3 = 43435 * (39101 * t + 478 * x0 - 3654 * x1 + 2085 * x2 + 631 * x3) ∧
    -2316 * x0 - 701 * x1 - 531 * x2 + 4059 * x3 = 43435 * (19636 * t + 240 * x0 - 1835 * x1 + 1047 * x2 + 317 * x3) ∧
    4059 * x0 - 2316 * x1 - 701 * x2 - 531 * x3 = 43435 * (30176 * t + 369 * x0 - 2820 * x1 + 1609 * x2 + 487 * x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem row0 {U0 U1 U2 U3 d : Nat} {t : Int}
    (ht : -531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384) - 701 * ((U3 : Int) - 384) = 43435 * t)
    (hn : 701 * U0 + 531 * U1 + 2316 * U3 + 196224 ≤ 4059 * U2 + 5559680) (hd : (4059 * U2 + 5559680 - (701 * U0 + 531 * U1 + 2316 * U3 + 196224)) / 43435 = d) :
    (-701 * ((U0 : Int) - 384) - 531 * ((U1 : Int) - 384) + 4059 * ((U2 : Int) - 384) - 2316 * ((U3 : Int) - 384)) / 43435 = (d : Int) - 128 := by
  have h : -701 * ((U0 : Int) - 384) - 531 * ((U1 : Int) - 384) + 4059 * ((U2 : Int) - 384) - 2316 * ((U3 : Int) - 384) = 43435 * (39101 * t + 478 * ((U0 : Int) - 384) - 3654 * ((U1 : Int) - 384) + 2085 * ((U2 : Int) - 384) + 631 * ((U3 : Int) - 384)) := by omega
  rw [h, Int.mul_ediv_cancel_left _ (by decide)]
  omega

theorem row1 {U0 U1 U2 U3 d : Nat} {t : Int}
    (ht : -531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384) - 701 * ((U3 : Int) - 384) = 43435 * t)
    (hn : 2316 * U0 + 701 * U1 + 531 * U2 + 196224 ≤ 4059 * U3 + 5559680) (hd : (4059 * U3 + 5559680 - (2316 * U0 + 701 * U1 + 531 * U2 + 196224)) / 43435 = d) :
    (-2316 * ((U0 : Int) - 384) - 701 * ((U1 : Int) - 384) - 531 * ((U2 : Int) - 384) + 4059 * ((U3 : Int) - 384)) / 43435 = (d : Int) - 128 := by
  have h : -2316 * ((U0 : Int) - 384) - 701 * ((U1 : Int) - 384) - 531 * ((U2 : Int) - 384) + 4059 * ((U3 : Int) - 384) = 43435 * (19636 * t + 240 * ((U0 : Int) - 384) - 1835 * ((U1 : Int) - 384) + 1047 * ((U2 : Int) - 384) + 317 * ((U3 : Int) - 384)) := by omega
  rw [h, Int.mul_ediv_cancel_left _ (by decide)]
  omega

theorem row2 {U0 U1 U2 U3 d : Nat} {t : Int}
    (ht : -531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384) - 701 * ((U3 : Int) - 384) = 43435 * t)
    (hn : 2316 * U1 + 701 * U2 + 531 * U3 + 196224 ≤ 4059 * U0 + 5559680) (hd : (4059 * U0 + 5559680 - (2316 * U1 + 701 * U2 + 531 * U3 + 196224)) / 43435 = d) :
    (4059 * ((U0 : Int) - 384) - 2316 * ((U1 : Int) - 384) - 701 * ((U2 : Int) - 384) - 531 * ((U3 : Int) - 384)) / 43435 = (d : Int) - 128 := by
  have h : 4059 * ((U0 : Int) - 384) - 2316 * ((U1 : Int) - 384) - 701 * ((U2 : Int) - 384) - 531 * ((U3 : Int) - 384) = 43435 * (30176 * t + 369 * ((U0 : Int) - 384) - 2820 * ((U1 : Int) - 384) + 1609 * ((U2 : Int) - 384) + 487 * ((U3 : Int) - 384)) := by omega
  rw [h, Int.mul_ediv_cancel_left _ (by decide)]
  omega

theorem row3 {U0 U1 U2 U3 d : Nat} {t : Int}
    (ht : -531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384) - 701 * ((U3 : Int) - 384) = 43435 * t)
    (hn : 531 * U0 + 2316 * U2 + 701 * U3 + 196224 ≤ 4059 * U1 + 5559680) (hd : (4059 * U1 + 5559680 - (531 * U0 + 2316 * U2 + 701 * U3 + 196224)) / 43435 = d) :
    (-531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384) - 701 * ((U3 : Int) - 384)) / 43435 = (d : Int) - 128 := by
  have h : -531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384) - 701 * ((U3 : Int) - 384) = 43435 * (1 * t) := by omega
  rw [h, Int.mul_ediv_cancel_left _ (by decide)]
  omega

theorem pull_of_U {V0 V1 V2 V3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 U0 U1 U2 U3 d0 d1 d2 d3 : Nat}
    (h0 : V0 + A0 + C0 + 256 - 2 * B0 = U0) (h1 : V1 + A1 + C1 + 256 - 2 * B1 = U1)
    (h2 : V2 + A2 + C2 + 256 - 2 * B2 = U2) (h3 : V3 + A3 + C3 + 256 - 2 * B3 = U3)
    (b0 : 2 * B0 ≤ 256) (b1 : 2 * B1 ≤ 256) (b2 : 2 * B2 ≤ 256) (b3 : 2 * B3 ≤ 256)
    (hd0 : (4059 * U2 + 5559680 - (701 * U0 + 531 * U1 + 2316 * U3 + 196224)) / 43435 = d0)
    (hd1 : (4059 * U3 + 5559680 - (2316 * U0 + 701 * U1 + 531 * U2 + 196224)) / 43435 = d1)
    (hd2 : (4059 * U0 + 5559680 - (2316 * U1 + 701 * U2 + 531 * U3 + 196224)) / 43435 = d2)
    (hd3 : (4059 * U1 + 5559680 - (531 * U0 + 2316 * U2 + 701 * U3 + 196224)) / 43435 = d3)
    (n0 : 701 * U0 + 531 * U1 + 2316 * U3 + 196224 ≤ 4059 * U2 + 5559680)
    (n1 : 2316 * U0 + 701 * U1 + 531 * U2 + 196224 ≤ 4059 * U3 + 5559680)
    (n2 : 2316 * U1 + 701 * U2 + 531 * U3 + 196224 ≤ 4059 * U0 + 5559680)
    (n3 : 531 * U0 + 2316 * U2 + 701 * U3 + 196224 ≤ 4059 * U1 + 5559680)
    (hcu : cls ((vOf V0 V1 V2 V3).sub (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3)) = 0) :
    pull (vOf V0 V1 V2 V3) (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3) = vOf d0 d1 d2 d3 := by
  -- u = v − e, with u_i = U_i − 384
  have e0 : ((V0 : Int) - 128) - (2 * (B0 : Int) - A0 - C0) = (U0 : Int) - 384 := by omega
  have e1 : ((V1 : Int) - 128) - (2 * (B1 : Int) - A1 - C1) = (U1 : Int) - 384 := by omega
  have e2 : ((V2 : Int) - 128) - (2 * (B2 : Int) - A2 - C2) = (U2 : Int) - 384 := by omega
  have e3 : ((V3 : Int) - 128) - (2 * (B3 : Int) - A3 - C3) = (U3 : Int) - 384 := by omega
  simp only [cls, V4.sub, vOf, corr, DD, e0, e1, e2, e3] at hcu
  obtain ⟨t, ht⟩ : ∃ t, -531 * ((U0 : Int) - 384) + 4059 * ((U1 : Int) - 384) - 2316 * ((U2 : Int) - 384)
      - 701 * ((U3 : Int) - 384) = 43435 * t := ⟨_, (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hcu)).symm.trans (Int.mul_comm _ _)⟩
  simp only [pull, V4.sub, V4.mulAdj, vOf, corr, DD, e0, e1, e2, e3, V4.mk.injEq]
  exact ⟨row0 ht n0 hd0, row1 ht n1 hd1, row2 ht n2 hd2, row3 ht n3 hd3⟩
theorem cls_vOf (d0 d1 d2 d3 : Nat) :
    (((fN d0 d1 d2 d3 + 21462) % 43435 : Nat) : Int) = cls (vOf d0 d1 d2 d3) := by
  simp only [cls, vOf, fN, DD]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Everything a passing check says, for abstract prefix counts. -/
theorem eo3_spec {V0 V1 V2 V3 κ a b c s1 s2 s3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 P : Nat}
    (hV0 : V0 < 256) (hV1 : V1 < 256) (hV2 : V2 < 256) (hV3 : V3 < 256)
    (hA0 : A0 ≤ 31) (hA1 : A1 ≤ 31) (hA2 : A2 ≤ 31) (hA3 : A3 ≤ 31)
    (hB0 : B0 ≤ 31) (hB1 : B1 ≤ 31) (hB2 : B2 ≤ 31) (hB3 : B3 ≤ 31)
    (hC0 : C0 ≤ 31) (hC1 : C1 ≤ 31) (hC2 : C2 ≤ 31) (hC3 : C3 ≤ 31) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hPd : P = eo3 κ a b c s1 s2 s3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 (V0 + A0 + C0 + 256 - 2 * B0)
      (V1 + A1 + C1 + 256 - 2 * B1) (V2 + A2 + C2 + 256 - 2 * B2) (V3 + A3 + C3 + 256 - 2 * B3))
    (hok : okP P = 1) :
    s1 < 85 ∧ s2 < 85 ∧ s3 < 85 ∧
    cls ((vOf V0 V1 V2 V3).sub (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3)) = 0 ∧
    pull (vOf V0 V1 V2 V3) (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3)
      = vOf (dP P 0) (dP P 1) (dP P 2) (dP P 3) ∧
    511 ≤ dP P 0 + dP P 1 + dP P 2 + dP P 3 ∧ dP P 0 + dP P 1 + dP P 2 + dP P 3 ≤ 513 ∧
    phN a s1 * 16 + phN b s2 * 4 + phN c s3 = κ ∧
    ((hP P : Nat) : Int) = cls (pull (vOf V0 V1 V2 V3) (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3)) ∧
    srcP P = a * 16 + b * 4 + c ∧
    corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 =
      ⟨(eP P 0 : Int) - 64, (eP P 1 : Int) - 64, (eP P 2 : Int) - 64, (eP P 3 : Int) - 64⟩ ∧
    ((neP P : Nat) : Int) = (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3).norm2 ∧ neP P ≤ 2318 ∧
    (riskyP P = 1 ↔ (s1 + s3 ≤ 2 * s2 + 1 ∧ 2 * s2 ≤ s1 + s3 + 1)) ∧
    dP P 0 < 256 ∧ dP P 1 < 256 ∧ dP P 2 < 256 ∧ dP P 3 < 256 := by
  simp only [eo3, eo4, force_eq] at hPd
  -- name the stage values
  obtain ⟨U0, hU0⟩ : ∃ U, V0 + A0 + C0 + 256 - 2 * B0 = U := ⟨_, rfl⟩
  rw [hU0] at hPd
  obtain ⟨U1, hU1⟩ : ∃ U, V1 + A1 + C1 + 256 - 2 * B1 = U := ⟨_, rfl⟩
  rw [hU1] at hPd
  obtain ⟨U2, hU2⟩ : ∃ U, V2 + A2 + C2 + 256 - 2 * B2 = U := ⟨_, rfl⟩
  rw [hU2] at hPd
  obtain ⟨U3, hU3⟩ : ∃ U, V3 + A3 + C3 + 256 - 2 * B3 = U := ⟨_, rfl⟩
  rw [hU3] at hPd
  obtain ⟨d0, hd0⟩ : ∃ d, (4059 * U2 + 128 * D - (701 * U0 + 531 * U1 + 2316 * U3 + 196224)) / D = d := ⟨_, rfl⟩
  rw [hd0] at hPd
  obtain ⟨d1, hd1⟩ : ∃ d, (4059 * U3 + 128 * D - (2316 * U0 + 701 * U1 + 531 * U2 + 196224)) / D = d := ⟨_, rfl⟩
  rw [hd1] at hPd
  obtain ⟨d2, hd2⟩ : ∃ d, (4059 * U0 + 128 * D - (2316 * U1 + 701 * U2 + 531 * U3 + 196224)) / D = d := ⟨_, rfl⟩
  rw [hd2] at hPd
  obtain ⟨d3, hd3⟩ : ∃ d, (4059 * U1 + 128 * D - (531 * U0 + 2316 * U2 + 701 * U3 + 196224)) / D = d := ⟨_, rfl⟩
  rw [hd3] at hPd
  simp only [D] at hd0 hd1 hd2 hd3 hPd
  have bd0 : d0 < 256 := by omega
  have bd1 : d1 < 256 := by omega
  have bd2 : d2 < 256 := by omega
  have bd3 : d3 < 256 := by omega
  generalize hne : absd (2 * B0) (A0 + C0) * absd (2 * B0) (A0 + C0) + absd (2 * B1) (A1 + C1) * absd (2 * B1) (A1 + C1)
      + absd (2 * B2) (A2 + C2) * absd (2 * B2) (A2 + C2) + absd (2 * B3) (A3 + C3) * absd (2 * B3) (A3 + C3) = ne
    at hPd
  have hneI : (ne : Int) = (corr A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3).norm2 := by
    rw [← hne]; push_cast
    rw [absd_sq, absd_sq, absd_sq, absd_sq]; simp only [corr, V4.norm2]; push_cast; grind
  have bne : ne < 16384 := by
    have h0 := msq ((2 * (B0 : Int) - A0 - C0) - 62); have h1 := msq ((2 * (B0 : Int) - A0 - C0) + 62)
    have h2 := msq ((2 * (B1 : Int) - A1 - C1) - 62); have h3 := msq ((2 * (B1 : Int) - A1 - C1) + 62)
    have h4 := msq ((2 * (B2 : Int) - A2 - C2) - 62); have h5 := msq ((2 * (B2 : Int) - A2 - C2) + 62)
    have h6 := msq ((2 * (B3 : Int) - A3 - C3) - 62); have h7 := msq ((2 * (B3 : Int) - A3 - C3) + 62)
    have q0 : (2 * (B0 : Int) - A0 - C0) * (2 * (B0 : Int) - A0 - C0) ≤ 3844 := by
      have := Int.mul_le_mul_of_nonneg_left (show 2 * (B0 : Int) - A0 - C0 + 62 ≥ 0 by omega) (show (0:Int) ≤ 62 - (2 * (B0 : Int) - A0 - C0) by omega)
      grind
    have q1 : (2 * (B1 : Int) - A1 - C1) * (2 * (B1 : Int) - A1 - C1) ≤ 3844 := by
      have := Int.mul_le_mul_of_nonneg_left (show 2 * (B1 : Int) - A1 - C1 + 62 ≥ 0 by omega) (show (0:Int) ≤ 62 - (2 * (B1 : Int) - A1 - C1) by omega)
      grind
    have q2 : (2 * (B2 : Int) - A2 - C2) * (2 * (B2 : Int) - A2 - C2) ≤ 3844 := by
      have := Int.mul_le_mul_of_nonneg_left (show 2 * (B2 : Int) - A2 - C2 + 62 ≥ 0 by omega) (show (0:Int) ≤ 62 - (2 * (B2 : Int) - A2 - C2) by omega)
      grind
    have q3 : (2 * (B3 : Int) - A3 - C3) * (2 * (B3 : Int) - A3 - C3) ≤ 3844 := by
      have := Int.mul_le_mul_of_nonneg_left (show 2 * (B3 : Int) - A3 - C3 + 62 ≥ 0 by omega) (show (0:Int) ≤ 62 - (2 * (B3 : Int) - A3 - C3) by omega)
      grind
    simp only [corr, V4.norm2] at hneI
    omega
  have bB0 : 2 * B0 ≤ 62 := by omega
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ :=
    packR_get (ok := b2n (decide (s1 < 85) && decide (s2 < 85) && decide (s3 < 85) &&
        fN U0 U1 U2 U3 % 43435 == 22484 && decide (511 ≤ d0 + d1 + d2 + d3) &&
        decide (d0 + d1 + d2 + d3 ≤ 513) && phN a s1 * 16 + phN b s2 * 4 + phN c s3 == κ &&
        decide (ne ≤ 2318)))
      (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3) (h := (fN d0 d1 d2 d3 + 21462) % 43435)
      (src := a * 16 + b * 4 + c) (e0 := 2 * B0 + 64 - (A0 + C0)) (e1 := 2 * B1 + 64 - (A1 + C1))
      (e2 := 2 * B2 + 64 - (A2 + C2)) (e3 := 2 * B3 + 64 - (A3 + C3)) (ne := ne)
      (risky := b2n (decide (s1 + s3 ≤ 2 * s2 + 1) && decide (2 * s2 ≤ s1 + s3 + 1)))
      (by simp only [b2n]; split <;> omega) bd0 bd1 bd2 bd3 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) bne (by simp only [b2n]; split <;> omega)
  rw [← hPd] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  rw [g0] at hok
  simp only [b2n] at hok
  split at hok
  case isFalse => omega
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hcls⟩, hsum1⟩, hsum2⟩, htgt⟩, hne2318⟩ := hcond
  have hcu := cls_of_U hU0 hU1 hU2 hU3 (by omega) (by omega) (by omega) (by omega) hcls
  have hpull := pull_of_U hU0 hU1 hU2 hU3 (by omega) (by omega) (by omega) (by omega) hd0 hd1 hd2 hd3
    (by omega) (by omega) (by omega) (by omega) hcu
  refine ⟨hs1, hs2, hs3, hcu, by rw [g1, g2, g3, g4]; exact hpull, by omega, by omega, htgt, ?_,
    g6, ?_, by rw [g11]; exact hneI, by omega, ?_, by omega, by omega, by omega, by omega⟩
  · rw [g5, hpull]; exact cls_vOf d0 d1 d2 d3
  · simp only [corr, g7, g8, g9, g10, V4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rw [g12]; simp only [b2n]; split <;> simp_all <;> omega

/-- The option encoded by `desc`. -/
def optOf (desc : Nat) : Opt :=
  mkOpt (desc % 4) (desc / 4 % 4) (desc / 16 % 4) (desc / 64 % 128) (desc / 8192 % 128) (desc / 1048576 % 128)

theorem corr_eq (a b c s1 s2 s3 : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (h1 : s1 < 86) (h2 : s2 < 86)
    (h3 : s3 < 86) :
    corr (qN a s1 0) (qN a s1 1) (qN a s1 2) (qN a s1 3) (qN b s2 0) (qN b s2 1) (qN b s2 2) (qN b s2 3)
      (qN c s3 0) (qN c s3 1) (qN c s3 2) (qN c s3 3) = (mkOpt a b c s1 s2 s3).e := by
  simp only [corr, mkOpt, qt, Qv, V4.smul, V4.sub, V4.add, qN_eq ha h1 (by decide : 0 < 4),
    qN_eq ha h1 (by decide : 1 < 4), qN_eq ha h1 (by decide : 2 < 4), qN_eq ha h1 (by decide : 3 < 4),
    qN_eq hb h2 (by decide : 0 < 4), qN_eq hb h2 (by decide : 1 < 4), qN_eq hb h2 (by decide : 2 < 4),
    qN_eq hb h2 (by decide : 3 < 4), qN_eq hc h3 (by decide : 0 < 4), qN_eq hc h3 (by decide : 1 < 4),
    qN_eq hc h3 (by decide : 2 < 4), qN_eq hc h3 (by decide : 3 < 4), V4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- What a passing option check says about the option `optOf desc`. -/
theorem evalP_spec {V0 V1 V2 V3 κ desc : Nat} (hV0 : V0 < 256) (hV1 : V1 < 256) (hV2 : V2 < 256)
    (hV3 : V3 < 256) (hok : okP (evalP V0 V1 V2 V3 κ desc) = 1) :
    Good (vOf V0 V1 V2 V3) κ (optOf desc) ∧
    pull (vOf V0 V1 V2 V3) (optOf desc).e =
      vOf (dP (evalP V0 V1 V2 V3 κ desc) 0) (dP (evalP V0 V1 V2 V3 κ desc) 1)
        (dP (evalP V0 V1 V2 V3 κ desc) 2) (dP (evalP V0 V1 V2 V3 κ desc) 3) ∧
    ((hP (evalP V0 V1 V2 V3 κ desc) : Nat) : Int) = cls (pull (vOf V0 V1 V2 V3) (optOf desc).e) ∧
    srcP (evalP V0 V1 V2 V3 κ desc) = (optOf desc).a * 16 + (optOf desc).b * 4 + (optOf desc).c ∧
    (optOf desc).e = ⟨(eP (evalP V0 V1 V2 V3 κ desc) 0 : Int) - 64, (eP (evalP V0 V1 V2 V3 κ desc) 1 : Int) - 64,
      (eP (evalP V0 V1 V2 V3 κ desc) 2 : Int) - 64, (eP (evalP V0 V1 V2 V3 κ desc) 3 : Int) - 64⟩ ∧
    ((neP (evalP V0 V1 V2 V3 κ desc) : Nat) : Int) = (optOf desc).e.norm2 ∧
    neP (evalP V0 V1 V2 V3 κ desc) ≤ 2318 ∧
    (riskyP (evalP V0 V1 V2 V3 κ desc) = 1 ↔ ((optOf desc).d2 = -1 ∨ (optOf desc).d2 = 0 ∨ (optOf desc).d2 = 1)) ∧
    dP (evalP V0 V1 V2 V3 κ desc) 0 < 256 ∧ dP (evalP V0 V1 V2 V3 κ desc) 1 < 256 ∧
    dP (evalP V0 V1 V2 V3 κ desc) 2 < 256 ∧ dP (evalP V0 V1 V2 V3 κ desc) 3 < 256 := by
  have ha : desc % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb : desc / 4 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hc : desc / 16 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hdef : evalP V0 V1 V2 V3 κ desc = eo3 κ (desc % 4) (desc / 4 % 4) (desc / 16 % 4) (desc / 64 % 128)
      (desc / 8192 % 128) (desc / 1048576 % 128)
      (qN (desc % 4) (desc / 64 % 128) 0) (qN (desc % 4) (desc / 64 % 128) 1)
      (qN (desc % 4) (desc / 64 % 128) 2) (qN (desc % 4) (desc / 64 % 128) 3)
      (qN (desc / 4 % 4) (desc / 8192 % 128) 0) (qN (desc / 4 % 4) (desc / 8192 % 128) 1)
      (qN (desc / 4 % 4) (desc / 8192 % 128) 2) (qN (desc / 4 % 4) (desc / 8192 % 128) 3)
      (qN (desc / 16 % 4) (desc / 1048576 % 128) 0) (qN (desc / 16 % 4) (desc / 1048576 % 128) 1)
      (qN (desc / 16 % 4) (desc / 1048576 % 128) 2) (qN (desc / 16 % 4) (desc / 1048576 % 128) 3)
      (V0 + qN (desc % 4) (desc / 64 % 128) 0 + qN (desc / 16 % 4) (desc / 1048576 % 128) 0 + 256
        - 2 * qN (desc / 4 % 4) (desc / 8192 % 128) 0)
      (V1 + qN (desc % 4) (desc / 64 % 128) 1 + qN (desc / 16 % 4) (desc / 1048576 % 128) 1 + 256
        - 2 * qN (desc / 4 % 4) (desc / 8192 % 128) 1)
      (V2 + qN (desc % 4) (desc / 64 % 128) 2 + qN (desc / 16 % 4) (desc / 1048576 % 128) 2 + 256
        - 2 * qN (desc / 4 % 4) (desc / 8192 % 128) 2)
      (V3 + qN (desc % 4) (desc / 64 % 128) 3 + qN (desc / 16 % 4) (desc / 1048576 % 128) 3 + 256
        - 2 * qN (desc / 4 % 4) (desc / 8192 % 128) 3) := by
    simp only [evalP, eo2, force_eq]
  have q31 (x r c : Nat) : qN x r c ≤ 31 := by simp only [qN]; omega
  rw [hdef] at hok ⊢
  obtain ⟨hs1, hs2, hs3, hcu, hpull, hsum1, hsum2, htgt, hh, hsrc, he, hne, hne2, hrisky, b0, b1, b2, b3⟩ :=
    eo3_spec hV0 hV1 hV2 hV3 (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) (q31 _ _ _)
      (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) (q31 _ _ _) ha hb hc rfl hok
  have hce := corr_eq (desc % 4) (desc / 4 % 4) (desc / 16 % 4) (desc / 64 % 128) (desc / 8192 % 128)
    (desc / 1048576 % 128) ha hb hc (by omega) (by omega) (by omega)
  rw [hce] at hcu hpull hh he hne
  have hoe : (optOf desc).e = (mkOpt (desc % 4) (desc / 4 % 4) (desc / 16 % 4) (desc / 64 % 128)
      (desc / 8192 % 128) (desc / 1048576 % 128)).e := rfl
  have hpm := pull_mul _ _ hcu
  have hps := mulM_sum (pull (vOf V0 V1 V2 V3) (mkOpt (desc % 4) (desc / 4 % 4) (desc / 16 % 4)
    (desc / 64 % 128) (desc / 8192 % 128) (desc / 1048576 % 128)).e)
  rw [hpm, hpull] at hps
  have hes := (mkOpt (desc % 4) (desc / 4 % 4) (desc / 16 % 4) (desc / 64 % 128)
    (desc / 8192 % 128) (desc / 1048576 % 128)).e
  have hqs1 := qt_sum (desc % 4) (desc / 64 % 128) ha (by omega)
  have hqs2 := qt_sum (desc / 4 % 4) (desc / 8192 % 128) hb (by omega)
  have hqs3 := qt_sum (desc / 16 % 4) (desc / 1048576 % 128) hc (by omega)
  refine ⟨⟨hs1, hs2, hs3, ha, hb, hc, rfl, ?_, rfl, ?_, hcu⟩, hpull, hh, hsrc, he, hne, hne2, ?_,
    b0, b1, b2, b3⟩
  · simp only [optOf, mkOpt, ← phN_eq hs1, ← phN_eq hs2, ← phN_eq hs3]; exact htgt
  · simp only [optOf, mkOpt, mkOpt, V4.sub, V4.sum, vOf, V4.smul, V4.add] at hps hqs1 hqs2 hqs3 ⊢
    simp only [qt, Qv, V4.sum] at hqs1 hqs2 hqs3 hps
    omega
  · rw [hrisky]; simp only [optOf, mkOpt]; omega

/-- What a passing lifting check says. -/
theorem liftOK_spec {V0 V1 V2 V3 κ desc n : Nat} (hV0 : V0 < 256) (hV1 : V1 < 256) (hV2 : V2 < 256)
    (hV3 : V3 < 256) (h : liftOK V0 V1 V2 V3 κ desc n = true) :
    Good (vOf V0 V1 V2 V3) κ (optOf desc) ∧ pull (vOf V0 V1 V2 V3) (optOf desc).e ≠ ⟨0, 0, 0, 0⟩ ∧
    (pull (vOf V0 V1 V2 V3) (optOf desc).e).norm2 < n ∧
    inFN (cls (pull (vOf V0 V1 V2 V3) (optOf desc).e)).toNat
      ((optOf desc).a * 16 + (optOf desc).b * 4 + (optOf desc).c) = true := by
  simp only [liftOK, force_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hnz⟩, hn⟩, hin⟩ := h
  obtain ⟨g, hpull, hh, hsrc, -, -, -, -, b0, b1, b2, b3⟩ := evalP_spec hV0 hV1 hV2 hV3 hok
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [hpull]; intro hz
    simp only [vOf, V4.mk.injEq] at hz
    simp only [nonzeroP, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnz
    omega
  · rw [hpull]
    have := absd_sq (dP (evalP V0 V1 V2 V3 κ desc) 0) 128
    have := absd_sq (dP (evalP V0 V1 V2 V3 κ desc) 1) 128
    have := absd_sq (dP (evalP V0 V1 V2 V3 κ desc) 2) 128
    have := absd_sq (dP (evalP V0 V1 V2 V3 κ desc) 3) 128
    simp only [normP] at hn
    simp only [vOf, V4.norm2]
    push_cast at *
    omega
  · rw [← hh, ← hsrc]; simpa using hin

/-! ### Bits -/

theorem testBit_high {x m : Nat} (hx : x < 2 ^ 511) (hm : 511 ≤ m) : x.testBit m = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hm))

theorem testBit_rot {x j k : Nat} (hx : x < 2 ^ 511) (hj : j < 511) (hk : k < 511) :
    (rot x j).testBit k = x.testBit ((k + j) % 511) := by
  simp only [rot, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  simp only [show decide (k < 511) = true from by simp [hk], Bool.true_and]
  by_cases hkj : k + j < 511
  · have h1 : (k + j) % 511 = k + j := Nat.mod_eq_of_lt hkj
    have h2 : decide (k ≥ 511 - j) = false := by simp; omega
    rw [h1, h2, Bool.false_and, Bool.or_false, Nat.add_comm]
  · have h1 : (k + j) % 511 = k - (511 - j) := by omega
    have h2 : decide (k ≥ 511 - j) = true := by simp; omega
    rw [h1, h2, Bool.true_and, testBit_high hx (by omega), Bool.false_or]

theorem testBit_orAll {l : List Nat} {k : Nat} (h : (orAll l).testBit k = true) :
    ∃ x ∈ l, x.testBit k = true := by
  have key : ∀ (acc : Nat) (l : List Nat), (l.foldl (· ||| ·) acc).testBit k = true →
      acc.testBit k = true ∨ ∃ x ∈ l, x.testBit k = true := by
    intro acc l
    induction l generalizing acc with
    | nil => intro h; exact Or.inl h
    | cons y ys ih =>
      intro h
      rcases ih _ h with h' | ⟨x, hx, hx'⟩
      · rw [Nat.testBit_or] at h'
        rcases Bool.or_eq_true_iff.mp h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr ⟨y, List.mem_cons_self .., h''⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
  rcases key 0 l h with h' | h'
  · simp at h'
  · exact h'

theorem testBit_FULL {k : Nat} (hk : k < 511) : FULL.testBit k = true := by
  simp [FULL, Nat.testBit_two_pow_sub_one, hk]

theorem inFN_spec {r κ : Nat} (h : inFN r κ = true) :
    riOf r < 3 ∧ κ < 64 ∧ r < 43435 ∧ (rowT (riOf r * 64 + κ)).testBit (r / 85) = true := by
  simp only [inFN, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, by simpa [D] using h.1.2, h.2⟩

theorem mod_shift (h k : Nat) :
    (h + 85 * k) % 43435 / 85 = (k + h / 85) % 511 ∧ (h + 85 * k) % 43435 % 85 = h % 85 := by
  constructor <;> omega

/-- Bit `k` of an option's mask: the source context lies in `F` of class `h + 85 k`. -/
theorem testBit_maskP {P k : Nat} (hh : hP P < 43435) (hri : riOf (hP P) < 3) (hs : srcP P < 64)
    (hk : k < 511) (hb : (maskP P).testBit k = true) : inFN ((hP P + 85 * k) % 43435) (srcP P) = true := by
  have hrow : rowN (riOf (hP P)) (srcP P) < 2 ^ 511 := Nat.mod_lt _ (Nat.two_pow_pos 511)
  have hj : hP P / 85 < 511 := by omega
  simp only [maskP] at hb
  rw [testBit_rot hrow hj hk] at hb
  simp only [rowN, Nat.testBit_mod_two_pow] at hb
  have hb' := (Bool.and_eq_true _ _).mp hb
  obtain ⟨hq, hr85⟩ := mod_shift (hP P) k
  have hr : riOf ((hP P + 85 * k) % 43435) = riOf (hP P) := by simp only [riOf, hr85]
  simp only [inFN, Bool.and_eq_true, decide_eq_true_eq, hr, hq]
  exact ⟨⟨⟨hri, hs⟩, by simp only [D]; omega⟩, hb'.2⟩

end KeranenAdditive.Kern
