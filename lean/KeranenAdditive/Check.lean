module

public import KeranenAdditive.Basic
public import KeranenAdditive.Data
public import KeranenAdditive.BaseData
public import Std.Data.HashMap

@[expose] public section

/-
  Executable checkers for the finite part of Theorem 1. Each returns Bool; the proof uses them via
  `native_decide` (compiled evaluation). Every condition the proof needs is recomputed from scratch
  inside the checker, so soundness does not depend on how option lists are generated.
-/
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

def DD : Int := 43435

/-- The class functional f(v) mod D (f = last row of adj(M)). -/
def cls (v : V4) : Int := (-531 * v.a + 4059 * v.b - 2316 * v.c - 701 * v.d) % DD

/-- Letter-count vector of the first r letters of φ(x). -/
def Qv (x r : Nat) : V4 := ⟨Q 0 x r, Q 1 x r, Q 2 x r, Q 3 x r⟩

def Qtab : Array V4 := Id.run do
  let mut t := #[]
  for x in [0:4] do
    for r in [0:86] do
      t := t.push (Qv x r)
  return t

def qt (x r : Nat) : V4 := Qtab[x * 86 + r]!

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

def admissibleD2 (d2 : Int) : Bool :=
  [-86, -85, -84, -1, 0, 1, 84, 85, 86].contains d2

def allOpts : Array Opt := Id.run do
  let mut out := #[]
  for a in [0:4] do
    for b in [0:4] do
      for c in [0:4] do
        for s1 in [0:85] do
          for s3 in [0:85] do
            for s2 in [0:85] do
              if admissibleD2 (2 * (s2 : Int) - s1 - s3) then
                out := out.push (mkOpt a b c s1 s2 s3)
  return out

/-- Options bucketed by (target context, class of e). -/
def buckets : Std.HashMap (Nat × Int) (Array Opt) := Id.run do
  let mut m : Std.HashMap (Nat × Int) (Array Opt) := {}
  for o in allOpts do
    let k := (o.tgt, cls o.e)
    m := m.insert k ((m.getD k #[]).push o)
  return m

def maskMap : Std.HashMap Int UInt64 := Id.run do
  let mut m : Std.HashMap Int UInt64 := {}
  for (v, mask, _) in classData do
    m := m.insert v mask
  return m

/-- The context mask of class r (0 if r is not a listed class). -/
def maskOf (r : Int) : UInt64 := maskMap.getD r 0

/-- κ ∈ F(class r). -/
def inF (r : Int) (κ : Nat) : Bool := (maskOf r >>> κ.toUInt64) &&& 1 == 1

/-- Everything the lifting step needs from option o for a target vector v of the same class. -/
def optGood (v : V4) (κ : Nat) (o : Opt) : Bool :=
  o.s1 < 85 && o.s2 < 85 && o.s3 < 85 && o.a < 4 && o.b < 4 && o.c < 4 &&
  o.e == (V4.smul 2 (qt o.b o.s2)).sub ((qt o.a o.s1).add (qt o.c o.s3)) &&
  phi o.a o.s1 * 16 + phi o.b o.s2 * 4 + phi o.c o.s3 == κ &&
  o.d2 == 2 * (o.s2 : Int) - o.s1 - o.s3 &&
  [-85, 0, 85].contains (v.sum - o.d2) &&
  cls (v.sub o.e) == 0

/-- The table agrees with the definition of Q. -/
def qtOK : Bool := (List.range 4).all fun x => (List.range 86).all fun r => qt x r == Qv x r

/-- Maximum correction size: ‖e‖² ≤ 2318 for every admissible option. -/
def corrBoundOK : Bool := allOpts.all fun o => o.e.norm2 ≤ 2318

/-- The pullback d = adj(v − e)/D. -/
def pull (v e : V4) : V4 :=
  let u := (v.sub e).mulAdj
  ⟨u.a / DD, u.b / DD, u.c / DD, u.d / DD⟩

/-- (S) Closure for ‖v‖² > 2500, per class r, context κ' ∈ F(r) and lift t = 85k (k < 511):
  some option o good for the representative v_r with src(o) ∈ F(class(pull v_r e) + 85k). -/
def closureOK : Bool :=
  classData.all fun (r, mask, repL) =>
    let vr := V4.ofList repL
    (List.range 64).all fun κ =>
      if (mask >>> κ.toUInt64) &&& 1 == 0 then true else
      let os := (buckets.getD (κ, r) #[]).filter (fun o => optGood vr κ o)
      let hs := os.map fun o => (o.a * 16 + o.b * 4 + o.c, cls (pull vr o.e))
      (List.range 511).all fun k =>
        hs.any fun (src, h0) => inF ((h0 + 85 * k) % DD) src

/-- One admissible lifting step for v (norm n) with target context κ. -/
def goodStep (v : V4) (κ : Nat) (o : Opt) : Bool :=
  optGood v κ o && (v.sum - o.d2 != 0 || !(o.e == v)) &&
  (pull v o.e).norm2 < v.norm2 && inF (cls (pull v o.e)) (o.a * 16 + o.b * 4 + o.c)

def mkV (x y z s : Nat) (off : Int) : V4 :=
  ⟨(x : Int) - off, (y : Int) - off, (z : Int) - off,
   ((s : Int) - 1) - ((x : Int) - off) - ((y : Int) - off) - ((z : Int) - off)⟩

/-- (M) Middle range 100 ≤ ‖v‖² ≤ 2500. -/
def middleOK : Bool :=
  (List.range 101).all fun x => (List.range 101).all fun y => (List.range 101).all fun z =>
  (List.range 3).all fun s =>
    let v := mkV x y z s 50
    !(100 ≤ v.norm2 && v.norm2 ≤ 2500) ||
    (List.range 64).all fun κ =>
      !(inF (cls v) κ) || (buckets.getD (κ, cls v) #[]).any fun o => goodStep v κ o

/-- Letter counts of the first n letters of K, computed through the substitution (log time). -/
def cntV : Nat → V4
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 => (cntV ((n + 1) / 85)).mulM.add (qt (K ((n + 1) / 85)) ((n + 1) % 85))
decreasing_by omega

def dV (i j k : Nat) : V4 := (V4.smul 2 (cntV j)).sub ((cntV i).add (cntV k))

/-- (B) Base requirements: nonzero v with ‖v‖² < 100, sum ∈ {−1,0,1}, κ ∈ F(class v). -/
def baseReq : List (V4 × Nat) :=
  (List.range 19).flatMap fun x => (List.range 19).flatMap fun y => (List.range 19).flatMap fun z =>
  (List.range 3).flatMap fun s =>
    let v := mkV x y z s 9
    if v.norm2 < 100 && !(v == ⟨0, 0, 0, 0⟩) then
      (List.range 64).filterMap fun κ => if inF (cls v) κ then some (v, κ) else none
    else []

def triples (acc : Array (Nat × Nat × Nat)) : List Nat → Array (Nat × Nat × Nat)
  | i :: a :: b :: rest => triples (acc.push (i, i + a, i + a + b)) rest
  | _ => acc

def baseWit : List (Nat × Nat × Nat) := (triples #[] ((baseStr.splitOn " ").map String.toNat!)).toList

def baseOK : Bool :=
  baseReq.length == baseWit.length &&
  (baseReq.zip baseWit).all fun ((v, κ), (i, j, k)) =>
    i < j && j < k && dV i j k == v && K i * 16 + K j * 4 + K k == κ

/-- Every class value that has a mask is listed in classData, with matching mask and a
  representative of that class. -/
def classDataOK : Bool :=
  classData.all (fun (r, mask, repL) =>
    repL.length == 4 && cls (V4.ofList repL) == r && [-1, 0, 1].contains (V4.ofList repL).sum && maskOf r == mask) &&
  (List.range 43435).all fun r => maskOf r == 0 || classData.any (fun e => e.1 == r)

/-- Every sum-zero class (value ≡ 0 mod 85) has a context. -/
def nonemptyOK : Bool :=
  (List.range 511).all fun k => (List.range 64).any fun κ => inF (85 * k) κ

/-- Coordinate sums of the table: |Q(x, r)| = r. -/
def qtSumOK : Bool := (List.range 4).all fun x => (List.range 86).all fun r => (qt x r).sum == r

/-- ‖e‖² ≤ 2318 for every correction with admissible D2. -/
def corrOK : Bool :=
  (List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
  (List.range 85).all fun s1 => (List.range 85).all fun s2 => (List.range 85).all fun s3 =>
    !admissibleD2 (2 * (s2 : Int) - s1 - s3) ||
    ((V4.smul 2 (qt b s2)).sub ((qt a s1).add (qt c s3))).norm2 ≤ 2318

end KeranenAdditive
