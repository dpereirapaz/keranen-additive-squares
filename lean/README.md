# Lean 4 formalisation (in progress)

Toolchain: Lean 4.37.0, core library only (no Mathlib). Build with `lake build`.

| File | Content | Status |
| --- | --- | --- |
| `KeranenAdditive/Basic.lean` | Keränen's g₈₅, the fixed point K, prefix counts, substitution matrix, Lemma 4 (lifting) | Proven |
| `KeranenAdditive/Contraction.lean` | ‖Md‖² ≥ 49‖d‖² via an explicit sum-of-squares identity | Proven |
| `KeranenAdditive/Statement.lean` | Theorem 1 (statement), Corollary 2 derived from Theorem 1 | Theorem 1 open (`sorry`) |

`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` for `lift` and `contraction`; `additive_square` additionally depends on `sorryAx` through Theorem 1.

Remaining work: the finite part of Theorem 1. The current certificate has about 1,533 classes × 61 contexts × 511 residue lifts (≈ 48 million closure facts) plus a base case that can be cut to the 4,616 differences of norm ≤ 9. Checking that in Lean's kernel needs a much smaller certificate or a verified checker; `native_decide` would be fast but adds a compiler-trust axiom.
