# Lean 4 formalisation

Theorem 1 and Corollary 2 are proved in Lean 4 with no `sorry`. The finite part of the proof is checked by
compiled code (`native_decide`). That means trusting the Lean compiler in addition to the kernel. See *Trust
base* below.

Toolchain: Lean 4.37.0, core library only (no Mathlib). Build with `lake build` (about 5 minutes and 1.5 GB
of RAM on two cores). Then run `lake env lean Axioms.lean`.

## What is proved

```lean
theorem every_difference (v : Fin 4 → Int) (hsum : v 0 + v 1 + v 2 + v 3 = 0)
    (hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0) : Realised v

theorem additive_square (w : Fin 4 → Int) :
    ∃ i m : Nat, 0 < m ∧ wsum w i m = wsum w (i + m) m
```

`Realised v` says there are `i` and `m ≥ 1` with P(K[i, i+m)) − P(K[i+m, i+2m)) = v. Here K is the fixed
point of Keränen's 85-uniform morphism, defined from the 85-letter word in `Basic.lean`.

## Trust base

`#print axioms every_difference` reports:

- `propext`, `Classical.choice`, `Quot.sound`: Lean's standard axioms;
- one `…native_decide.ax_1_1` per finite check (8 in all), listed in `Facts.lean`.

Each of the eight is the claim that a Boolean function in `Check.lean` evaluates to `true` when compiled.
They are trusted to the extent the Lean compiler is. They are not checked by the kernel. A kernel-only check
(`decide +kernel`) of the same functions would remove these axioms. It is a matter of compute, not of the
proof: at the kernel speed we measured, it needs a machine with 32–64 GB of RAM running for some hours.

## Files

| File | Content |
| --- | --- |
| `Basic.lean` | g₈₅, the fixed point K, prefix counts, the substitution matrix M, the lifting lemma |
| `Contraction.lean` | ‖Md‖² ≥ 49‖d‖² (sum-of-squares identity) |
| `Statement.lean` | Definitions in the statements (`Realised`, `wsum`) |
| `Data.lean` | Certificate F: a 64-bit context mask for each of the 1,533 residue classes of Z⁴/MZ⁴ with coordinate sum in {−1, 0, 1} |
| `BaseData.lean` | 384,816 position triples in K, one for each pair (v, context) with ‖v‖² < 100 |
| `Check.lean` | The finite checkers, written as plain Boolean functions |
| `Facts.lean` | The eight `native_decide` evaluations |
| `Proof.lean` | Soundness: the checks imply Theorem 1 (strong induction on ‖v‖²) |
| `Main.lean` | Theorem 1 and Corollary 2 |
| `RunCheck.lean` | Executable that runs the same checkers outside the proof (`lake build runcheck`) |

## How the proof works

`RealV v κ` means there are positions i < j < k in K with 2C(j) − C(i) − C(k) = v and cut letters
(K i, K j, K k) = κ, where C(n) is the letter-count vector of K[0, n). The proof shows, by strong
induction on ‖v‖², that `RealV v κ` holds for every nonzero v with coordinate sum in {−1, 0, 1} and every
κ ∈ F(class v).

- **Base, ‖v‖² < 100** (`baseOK`): for each of the 384,816 pairs (v, κ), the checker recomputes the
  counts at the listed positions and confirms the difference and the cut letters. It uses a log-time count
  function, `cntV`, which is proved equal to the definition (`cntV_eq`). The listed positions are data only:
  a single wrong witness makes the build fail. We tested this by shifting one witness by one position.
- **Middle, 100 ≤ ‖v‖² ≤ 2500** (`middleOK`): for each such v and κ, the checker finds a lifting option
  (shifts s₁, s₂, s₃ and source context). The option must satisfy all of these:
  - d = adj(M)(v − e)/det M is exact and nonzero;
  - d has coordinate sum in {−1, 0, 1};
  - ‖d‖² < ‖v‖²;
  - the source context lies in F(class d).

  The lifting lemma then turns `RealV d src` into `RealV v κ`.
- **Closure, ‖v‖² > 2500** (`closureOK`): the checker verifies the same step once for each class, using a
  class representative and each of the 511 sum-zero class shifts. The proof transfers it to any v in that
  class. Decreasing norm follows from the contraction bound and ‖e‖² ≤ 2318 (`corrOK`).
- **Theorem 1**: every sum-zero class has a context (`nonemptyOK`). A realisation with coordinate sum 0 has
  j − i = k − j, so it is an adjacent pair of equal-length blocks.

The threshold of 100 is set by the data: at 80, `middleOK` fails on 12 vectors of norm² 82–87, which have
only the degenerate option d = 0. They are covered by the base instead.
