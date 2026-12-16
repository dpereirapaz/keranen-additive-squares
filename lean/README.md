# Lean 4 formalisation

Theorem 1 and Corollary 2 are proved in Lean 4 with no `sorry`. The finite part of the proof is checked by
compiled code (`native_decide`). That means trusting the Lean compiler in addition to the kernel. See *Trust
base* below.

Toolchain: Lean 4.37.0, core library only (no Mathlib), using Lean's module system. Build with `lake build`
(about 5 minutes and 1.5 GB of RAM on two cores). Then run `lake env lean Axioms.lean`.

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
| `Challenge.lean` | The statements a reader audits: definitions (core Lean only) and the two theorems, with `sorry` |
| `Solution.lean` | The same two theorems, proved from the development |
| `comparator.json`, `formalization.yaml` | Palomar submission files |
| `scripts/` | Palomar's local checks: `check-lean-sources.py`, `validate-formalization.rb`, `verify-comparator.sh` |
| `Defs.lean` | The statement's definitions, kept identical to those in `Challenge.lean` |
| `Basic.lean` | Facts about K, prefix counts, the substitution matrix M, the lifting lemma |
| `Contraction.lean` | ‖Md‖² ≥ 49‖d‖² (sum-of-squares identity) |
| `Statement.lean` | `wsum` as a weighted count |
| `Data.lean` | Certificate F: a 64-bit context mask for each of the 1,533 residue classes of Z⁴/MZ⁴ with coordinate sum in {−1, 0, 1} |
| `BaseData.lean` | 384,816 position triples in K, one for each pair (v, context) with ‖v‖² < 100 |
| `Check.lean` | The finite checkers, written as plain Boolean functions |
| `Facts.lean` | The eight `native_decide` evaluations |
| `Proof.lean` | Soundness: the checks imply Theorem 1 (strong induction on ‖v‖²) |
| `Main.lean` | Theorem 1 and Corollary 2 (development names `…_proof`) |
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

## Palomar status

The project follows Palomar's layout and passes its local checks:

- `scripts/check-lean-sources.py`: every source file uses the module system and is within the size limits;
- `scripts/validate-formalization.rb`: the metadata is complete;
- `scripts/verify-comparator.sh` (needs `bwrap`): Comparator confirms that `Solution` proves exactly the
  statements in `Challenge`. It then rejects the snapshot, as expected, because of the eight
  `native_decide` axioms. Palomar permits only `propext`, `Quot.sound` and `Classical.choice`.

So the snapshot is not yet eligible. Palomar replays every proof in Lean's kernel and in a second,
independent kernel, so the finite checks must run there.

## Kernel cost and the plan to reach it

Measured on Lean 4.37.0, two cores:

- the kernel runs about 35,000 simple loop steps per second;
- one lifting-option check written with `Nat` arithmetic takes about 1.3 ms. With `Int` arithmetic it is
  several times slower and hits the kernel's recursion limit.

The current certificate is far too large for the kernel. The closure needs about 48 million facts. The
middle range searches over about 1.5 million vectors × 61 contexts. The base has 384,816 explicit
witnesses. In the kernel that would take days.

A redesigned certificate, already computed in Python, needs about 736,000 option checks:

- **No middle range.** For n ≥ 100 the norm decreases automatically (‖e‖² ≤ 2318). The only obstacle is
  the degenerate case d = 0, which happens only when v = e. Each (class, context) target now gets a few
  options that cover all 511 class shifts twice, with distinct corrections e. Then one of the two always
  has e ≠ v.
- **Closure:** 93,072 targets, 343,665 options in total (3.7 per target). The 511-shift coverage is checked
  with bit masks.
- **Exceptions:** 14,485 targets cannot be double-covered. They need 8,045 entries with an alternative
  option for the vector v = e.
- **Base (‖v‖² < 100):** 378,160 pairs follow from one lifting step to a smaller vector. Only 6,656 need
  explicit positions in K.

At the measured speed this is about 15–20 minutes per kernel. The symmetry of K under the letter
rotation c ↦ c + 1 could cut that by about four. The soundness proof needs reworking for the new checkers
(Nat-encoded vectors, bit-mask coverage, the exception case). The statements in `Challenge.lean` do not
change.
