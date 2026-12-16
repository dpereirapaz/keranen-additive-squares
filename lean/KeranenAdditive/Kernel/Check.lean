module

public import KeranenAdditive.Kernel.Consts
public import KeranenAdditive.Basic

@[expose] public section

/-!
# Kernel-checkable certificate checkers

Plain `Nat` arithmetic only (no `Int`, `Array`, hash maps or machine integers), so that Lean's kernel
evaluates them quickly with its built-in big-number operations. Integer vectors are stored with an
offset: a coordinate `x` is stored as `x + 128`.

Data tables (in `Consts`):
* `QT`: the prefix counts `Q c x r` (5 bits each);
* `PN`: Keränen's word `p` (2 bits per letter);
* `rowT`: the certificate `F`: bit `j` of row `ri * 64 + κ` says that context `κ` belongs to `F` of the
  residue class `ρ_ri + 85 j`, where `ρ_0 = 0`, `ρ_1 = 64`, `ρ_2 = 21` (coordinate sums 0, 1, −1);
* `repT`: a representative of each of these 1,533 classes (four 8-bit offset coordinates).
Both are binary trees of comparisons, so a lookup touches only small numbers.
-/

namespace KeranenAdditive.Kern

def D : Nat := 43435

/-- `Q c x r`, read from the table. -/
def qN (x r c : Nat) : Nat := QT / 2 ^ (5 * ((x * 86 + r) * 4 + c)) % 32

def pN (s : Nat) : Nat := PN / 2 ^ (2 * s) % 4

def phN (a s : Nat) : Nat := (pN s + a) % 4

/-- The class functional `f = (−531, 4059, −2316, −701)`, with coefficients reduced mod `D`. -/
def fN (x0 x1 x2 x3 : Nat) : Nat := 42904 * x0 + 4059 * x1 + 41119 * x2 + 42734 * x3

/-- `|a − b|`. -/
def absd (a b : Nat) : Nat := (a - b) + (b - a)

/-- Index of the residue `r mod 85` among 0, 64, 21 (3 if it is none of them). -/
def riOf (r : Nat) : Nat :=
  if r % 85 = 0 then 0 else if r % 85 = 64 then 1 else if r % 85 = 21 then 2 else 3

def rhoOf (ri : Nat) : Nat := if ri = 0 then 0 else if ri = 1 then 64 else 21

/-- `κ ∈ F(r)`. -/
def inFN (r κ : Nat) : Bool :=
  decide (riOf r < 3) && decide (κ < 64) && decide (r < D) &&
    (rowT (riOf r * 64 + κ)).testBit (r / 85)

/-- The 511 bits of row `(ri, src)`: bit `j` says `src ∈ F(ρ_ri + 85 j)`. -/
def rowN (ri src : Nat) : Nat := rowT (ri * 64 + src) % 2 ^ 511

def FULL : Nat := 2 ^ 511 - 1

/-- Cyclic rotation of a 511-bit mask: bit `k` of the result is bit `(k + j) % 511` of `x`. -/
def rot (x j : Nat) : Nat := (x >>> j ||| x <<< (511 - j)) % 2 ^ 511

/-- Representative of class `ρ_ri + 85 j`, offset coordinates. -/
def repN (ri j i : Nat) : Nat := repT (ri * 511 + j) / 2 ^ (8 * i) % 256

/-- `force n k = k n`, but the kernel reduces `n` to a literal before passing it on, so that a value used
  several times is computed once. -/
def force {α : Sort u} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m + 1)) n

theorem force_eq {α : Sort u} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- Compiled code skips the recursor (which would count down from `n`). -/
def forceImpl {α : Sort u} (n : Nat) (k : Nat → α) : α := k n

@[csimp] theorem force_eq_impl : @force = @forceImpl := by
  funext α n k; exact force_eq n k

/-- Packed result of an option (bit offsets): ok @0 (1 bit); `d_i + 128` @1, 9, 17, 25 (8 bits each);
  class `h` of `d` @33 (16 bits); `src` @49 (6 bits); `e_i + 64` @55, 62, 69, 76 (7 bits each);
  `‖e‖²` @83 (14 bits); risky @97 (1 bit). -/
def packR (ok d0 d1 d2 d3 h src e0 e1 e2 e3 ne risky : Nat) : Nat :=
  ok + 2 * d0 + 512 * d1 + 131072 * d2 + 33554432 * d3 + 8589934592 * h + 562949953421312 * src
    + 36028797018963968 * e0 + 4611686018427387904 * e1 + 590295810358705651712 * e2
    + 75557863725914323419136 * e3 + 9671406556917033397649408 * ne
    + 158456325028528675187087900672 * risky

def okP (P : Nat) : Nat := P % 2
def dP (P i : Nat) : Nat :=
  match i with
  | 0 => P / 2 % 256
  | 1 => P / 512 % 256
  | 2 => P / 131072 % 256
  | _ => P / 33554432 % 256
def hP (P : Nat) : Nat := P / 8589934592 % 65536
def srcP (P : Nat) : Nat := P / 562949953421312 % 64
def eP (P i : Nat) : Nat :=
  match i with
  | 0 => P / 36028797018963968 % 128
  | 1 => P / 4611686018427387904 % 128
  | 2 => P / 590295810358705651712 % 128
  | _ => P / 75557863725914323419136 % 128
def neP (P : Nat) : Nat := P / 9671406556917033397649408 % 16384
def riskyP (P : Nat) : Nat := P / 158456325028528675187087900672 % 2

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Stage 4: from the corrections and `d_i + 128`, assemble the packed result. -/
def eo4 (κ a b c s1 s2 s3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 U0 U1 U2 U3 d0 d1 d2 d3 ne : Nat) : Nat :=
  packR
    (b2n (decide (s1 < 85) && decide (s2 < 85) && decide (s3 < 85) &&
      fN U0 U1 U2 U3 % D == 22484 &&
      decide (511 ≤ d0 + d1 + d2 + d3) && decide (d0 + d1 + d2 + d3 ≤ 513) &&
      phN a s1 * 16 + phN b s2 * 4 + phN c s3 == κ && decide (ne ≤ 2318)))
    d0 d1 d2 d3 ((fN d0 d1 d2 d3 + 21462) % D) (a * 16 + b * 4 + c)
    (2 * B0 + 64 - (A0 + C0)) (2 * B1 + 64 - (A1 + C1)) (2 * B2 + 64 - (A2 + C2)) (2 * B3 + 64 - (A3 + C3)) ne
    (b2n (decide (s1 + s3 ≤ 2 * s2 + 1) && decide (2 * s2 ≤ s1 + s3 + 1)))

/-- `(d_i + 128) D = adj_i(u) + 128 D`, with `U = u + 384` and `adj(u) = adj(U) − 384 · 511`. -/
def eo3 (κ a b c s1 s2 s3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 U0 U1 U2 U3 : Nat) : Nat :=
  force ((4059 * U2 + 128 * D - (701 * U0 + 531 * U1 + 2316 * U3 + 196224)) / D) fun d0 =>
  force ((4059 * U3 + 128 * D - (2316 * U0 + 701 * U1 + 531 * U2 + 196224)) / D) fun d1 =>
  force ((4059 * U0 + 128 * D - (2316 * U1 + 701 * U2 + 531 * U3 + 196224)) / D) fun d2 =>
  force ((4059 * U1 + 128 * D - (531 * U0 + 2316 * U2 + 701 * U3 + 196224)) / D) fun d3 =>
  force (absd (2 * B0) (A0 + C0) * absd (2 * B0) (A0 + C0) + absd (2 * B1) (A1 + C1) * absd (2 * B1) (A1 + C1)
      + absd (2 * B2) (A2 + C2) * absd (2 * B2) (A2 + C2) + absd (2 * B3) (A3 + C3) * absd (2 * B3) (A3 + C3))
    fun ne => eo4 κ a b c s1 s2 s3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 U0 U1 U2 U3 d0 d1 d2 d3 ne

/-- Stage 2: the prefix counts and `U_i = v_i − e_i + 384`. -/
def eo2 (V0 V1 V2 V3 κ a b c s1 s2 s3 : Nat) : Nat :=
  force (qN a s1 0) fun A0 => force (qN a s1 1) fun A1 => force (qN a s1 2) fun A2 =>
  force (qN a s1 3) fun A3 => force (qN b s2 0) fun B0 => force (qN b s2 1) fun B1 =>
  force (qN b s2 2) fun B2 => force (qN b s2 3) fun B3 => force (qN c s3 0) fun C0 =>
  force (qN c s3 1) fun C1 => force (qN c s3 2) fun C2 => force (qN c s3 3) fun C3 =>
  force (V0 + A0 + C0 + 256 - 2 * B0) fun U0 => force (V1 + A1 + C1 + 256 - 2 * B1) fun U1 =>
  force (V2 + A2 + C2 + 256 - 2 * B2) fun U2 => force (V3 + A3 + C3 + 256 - 2 * B3) fun U3 =>
  eo3 κ a b c s1 s2 s3 A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3 U0 U1 U2 U3

/-- Evaluate option `desc` (fields a, b, c: 2 bits; s₁, s₂, s₃: 7 bits) for the target vector with offset
  coordinates `V` and target context `κ`; packed result as in `packR`. -/
def evalP (V0 V1 V2 V3 κ desc : Nat) : Nat :=
  force (desc % 4) fun a => force (desc / 4 % 4) fun b => force (desc / 16 % 4) fun c =>
  force (desc / 64 % 128) fun s1 => force (desc / 8192 % 128) fun s2 =>
  force (desc / 1048576 % 128) fun s3 => eo2 V0 V1 V2 V3 κ a b c s1 s2 s3

/-- ‖d‖² and d ≠ 0, read from a packed result. -/
def normP (P : Nat) : Nat :=
  absd (dP P 0) 128 * absd (dP P 0) 128 + absd (dP P 1) 128 * absd (dP P 1) 128
    + absd (dP P 2) 128 * absd (dP P 2) 128 + absd (dP P 3) 128 * absd (dP P 3) 128

def nonzeroP (P : Nat) : Bool := !(dP P 0 == 128 && dP P 1 == 128 && dP P 2 == 128 && dP P 3 == 128)

/-- One lifting step for the vector with offset coordinates `V`, norm `n`, context `κ`: `d ≠ 0`,
  `‖d‖² < n`, and the source context lies in `F(class d)`. -/
def liftOK (V0 V1 V2 V3 κ desc n : Nat) : Bool :=
  force (evalP V0 V1 V2 V3 κ desc) fun P =>
    okP P == 1 && nonzeroP P && decide (normP P < n) && inFN (hP P) (srcP P)

/-- The 511-bit mask of an option: bit `k` says `src ∈ F(h + 85 k)`. -/
def maskP (P : Nat) : Nat := rot (rowN (riOf (hP P)) (srcP P)) (hP P / 85)

def orAll (l : List Nat) : Nat := l.foldl (· ||| ·) 0

/-- The options of a closure record: a count (3 bits) then 56-bit fields (desc 27 | flag 2 | alt 27). -/
def fields (rec : Nat) : List Nat :=
  (List.range (rec % 8)).map fun i => rec / 8 / 2 ^ (56 * i) % 2 ^ 56

/-- The exceptional vectors (offset coordinates packed in bytes), covered by the base. -/
def excN (V0 V1 V2 V3 : Nat) : Bool := excL.contains (V0 + 256 * V1 + 65536 * V2 + 16777216 * V3)

/-- An option can meet the degenerate case `v = e` (so `d = 0`) only if `‖e‖² ≥ 65` and its gap rule
  allows coordinate sum in {−1, 0, 1}. -/
def needAlt (P : Nat) : Bool := decide (65 ≤ neP P) && riskyP P == 1

/-- Final test of a closure target, on evaluated options `(P, mask, flag, alt)`: all options are good for
  the representative, their masks cover the 511 class shifts, and every option that can meet the
  degenerate case carries a verified alternative step for the vector `v = e`, or `v = e` is one of the
  exceptional vectors covered by the base. -/
def tfinal (κ : Nat) (acc : List (Nat × Nat × Nat × Nat)) : Bool :=
  !acc.isEmpty && acc.all (fun x => okP x.1 == 1) && orAll (acc.map (·.2.1)) == FULL &&
  acc.all fun x => !needAlt x.1 ||
    (x.2.2.1 == 1 &&
      liftOK (eP x.1 0 + 64) (eP x.1 1 + 64) (eP x.1 2 + 64) (eP x.1 3 + 64) κ x.2.2.2 (neP x.1)) ||
    (x.2.2.1 == 2 && excN (eP x.1 0 + 64) (eP x.1 1 + 64) (eP x.1 2 + 64) (eP x.1 3 + 64))

def tgo (V0 V1 V2 V3 κ : Nat) : List Nat → List (Nat × Nat × Nat × Nat) → Bool
  | [], acc => tfinal κ acc
  | f :: fs, acc =>
    force f fun f => force (evalP V0 V1 V2 V3 κ (f % 2 ^ 27)) fun P => force (maskP P) fun m =>
      tgo V0 V1 V2 V3 κ fs ((P, m, f / 2 ^ 27 % 4, f / 2 ^ 29) :: acc)

/-- A closure target `(class of V, κ)`, see `tfinal`. -/
def targetOK (V0 V1 V2 V3 κ rec : Nat) : Bool := tgo V0 V1 V2 V3 κ (fields rec) []

/-- The representative of class `ρ_ri + 85 j` has that class and the coordinate sum of `ri`. -/
def repOK (ri j : Nat) : Bool :=
  (fN (repN ri j 0) (repN ri j 1) (repN ri j 2) (repN ri j 3) + 21462) % D == rhoOf ri + 85 * j &&
  repN ri j 0 + repN ri j 1 + repN ri j 2 + repN ri j 3 + (if ri = 2 then 1 else 0) ==
    512 + (if ri = 1 then 1 else 0)

/-- Contexts `κ, …, κ + n − 1` of class `ρ_ri + 85 j` (representative `V`): each context in `F` of the
  class consumes one record; `cont` continues with the remaining records. -/
def ctxGo (ri j V0 V1 V2 V3 : Nat) (cont : List Nat → Bool) (n : Nat) : Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ data => cont data)
    (fun _ go κ data =>
      force κ fun κ =>
      if inFN (rhoOf ri + 85 * j) κ then
        match data with
        | [] => false
        | rec :: rest => if targetOK V0 V1 V2 V3 κ rec then go (κ + 1) rest else false
      else go (κ + 1) data) n

/-- Classes `ρ_ri + 85 j` for `j, …, j + n − 1`. -/
def closGo (ri n : Nat) : Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ data => data.isEmpty)
    (fun _ go j data =>
      force j fun j =>
      force (repN ri j 0) fun V0 => force (repN ri j 1) fun V1 =>
      force (repN ri j 2) fun V2 => force (repN ri j 3) fun V3 =>
      if repOK ri j then ctxGo ri j V0 V1 V2 V3 (go (j + 1)) 64 0 data else false) n

def closChunkOK (ri lo hi : Nat) (data : List Nat) : Bool :=
  decide (hi ≤ 511) && decide (lo ≤ hi) && decide (ri < 3) && closGo ri (hi - lo) lo data

/-! ### Base -/

/-- `K n`, by digits (correct when `n < 85 ^ fuel`). -/
def KN : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else phN (KN f (n / 85)) (n % 85)

/-- Letter counts of the first `n` letters of `K`, packed in 24-bit fields (correct when
  `n < 85 ^ fuel`). -/
def cntP : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 0 else
    force (cntP f (n / 85)) fun p => force (KN f (n / 85)) fun x =>
      (19 * (p % 2 ^ 24) + 18 * (p / 2 ^ 24 % 2 ^ 24) + 27 * (p / 2 ^ 48 % 2 ^ 24) + 21 * (p / 2 ^ 72)
          + qN x (n % 85) 0)
      + 2 ^ 24 * ((21 * (p % 2 ^ 24) + 19 * (p / 2 ^ 24 % 2 ^ 24) + 18 * (p / 2 ^ 48 % 2 ^ 24)
          + 27 * (p / 2 ^ 72) + qN x (n % 85) 1)
      + 2 ^ 24 * ((27 * (p % 2 ^ 24) + 21 * (p / 2 ^ 24 % 2 ^ 24) + 19 * (p / 2 ^ 48 % 2 ^ 24)
          + 18 * (p / 2 ^ 72) + qN x (n % 85) 2)
      + 2 ^ 24 * (18 * (p % 2 ^ 24) + 27 * (p / 2 ^ 24 % 2 ^ 24) + 21 * (p / 2 ^ 48 % 2 ^ 24)
          + 19 * (p / 2 ^ 72) + qN x (n % 85) 3)))

def cP (p c : Nat) : Nat := if c = 3 then p / 2 ^ 72 else p / 2 ^ (24 * c) % 2 ^ 24

/-- An explicit witness: positions `i < j < k` (below 2²⁴) with `2C(j) − C(i) − C(k) = v` and cut
  letters `κ`. -/
def tripleOK (V0 V1 V2 V3 κ i j k : Nat) : Bool :=
  force (cntP 5 i) fun Ci => force (cntP 5 j) fun Cj => force (cntP 5 k) fun Ck =>
  decide (i < j) && decide (j < k) && decide (k < 2 ^ 24) &&
  2 * cP Cj 0 + 128 == cP Ci 0 + cP Ck 0 + V0 && 2 * cP Cj 1 + 128 == cP Ci 1 + cP Ck 1 + V1 &&
  2 * cP Cj 2 + 128 == cP Ci 2 + cP Ck 2 + V2 && 2 * cP Cj 3 + 128 == cP Ci 3 + cP Ck 3 + V3 &&
  KN 5 i * 16 + KN 5 j * 4 + KN 5 k == κ

/-- The class of the vector with offset coordinates `V`. -/
def clsN (V0 V1 V2 V3 : Nat) : Nat := (fN V0 V1 V2 V3 + 21462) % D

def norm2N (V0 V1 V2 V3 : Nat) : Nat :=
  absd V0 128 * absd V0 128 + absd V1 128 * absd V1 128 + absd V2 128 * absd V2 128
    + absd V3 128 * absd V3 128

def baseRecOK (V0 V1 V2 V3 κ rec : Nat) : Bool :=
  if rec % 2 = 0 then liftOK V0 V1 V2 V3 κ (rec / 2) (norm2N V0 V1 V2 V3)
  else tripleOK V0 V1 V2 V3 κ (rec / 2 % 2 ^ 24) (rec / 2 % 2 ^ 24 + rec / 2 ^ 25 % 2 ^ 24)
    (rec / 2 % 2 ^ 24 + rec / 2 ^ 25 % 2 ^ 24 + rec / 2 ^ 49 % 2 ^ 24)

/-- Contexts `κ, …` of the base vector `V`: each context in `F(class V)` consumes one record. -/
def bctxGo (V0 V1 V2 V3 r : Nat) (cont : List Nat → Bool) (n : Nat) : Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ data => cont data)
    (fun _ go κ data =>
      force κ fun κ =>
      if inFN r κ then
        match data with
        | [] => false
        | rec :: rest => if baseRecOK V0 V1 V2 V3 κ rec then go (κ + 1) rest else false
      else go (κ + 1) data) n

/-- The base vector with offset coordinates `(V0, V1, V2, s + 511 − V0 − V1 − V2)` (coordinate sum
  `s − 1`) is required when it is nonzero and `‖v‖² < 65`, or it is exceptional. -/
def bvalid (V0 V1 V2 s : Nat) : Bool :=
  decide (V0 + V1 + V2 ≤ s + 511) &&
  decide (0 < norm2N V0 V1 V2 (s + 511 - V0 - V1 - V2)) &&
  (decide (norm2N V0 V1 V2 (s + 511 - V0 - V1 - V2) < 65) || excN V0 V1 V2 (s + 511 - V0 - V1 - V2))

/-- Vectors `u, …, u + n − 1` of the chunk `(x, y)` (first coordinates `x − 9`, `y − 9`), where
  `u = z * 3 + s`, third coordinate `z − 9`, coordinate sum `s − 1`. -/
def baseGo (x y n : Nat) : Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ data => data.isEmpty)
    (fun _ go u data =>
      force u fun u =>
      if bvalid (x + 119) (y + 119) (u / 3 + 119) (u % 3) then
        force (u % 3 + 511 - (x + 119) - (y + 119) - (u / 3 + 119)) fun V3 =>
        force (clsN (x + 119) (y + 119) (u / 3 + 119) V3) fun r =>
        bctxGo (x + 119) (y + 119) (u / 3 + 119) V3 r (go (u + 1)) 64 0 data
      else go (u + 1) data) n

/-- Base chunk `(x, y)`: all vectors with first coordinates `x − 9, y − 9`. -/
def baseChunkOK (x y : Nat) (data : List Nat) : Bool :=
  decide (x < 19) && decide (y < 19) && baseGo x y 57 0 data

/-- Every sum-zero class has a context. -/
def nonemptyOK : Bool := (List.range 511).all fun j => (List.range 64).any fun κ => inFN (85 * j) κ

/-- The tables agree with the definitions of `Q` and `p`; counts in a block are at most 27. -/
def tablesOK : Bool :=
  ((List.range 4).all fun x => (List.range 86).all fun r => (List.range 4).all fun c =>
    qN x r c == Q c x r && decide (qN x r c ≤ 27)) &&
  (List.range 85).all fun s => pN s == pAt s

end KeranenAdditive.Kern
