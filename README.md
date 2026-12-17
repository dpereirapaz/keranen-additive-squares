# Every integer weighting of Keränen's word contains an additive square

> **Status, 17 December 2026: this result is not new.** A specialist in the field has told us (private communication) that it was already known, though not published because it was considered a weak result. We make no claim of novelty or significance. The repository is kept as a worked example of a fully machine-checked formalisation and as the record of a case study on AI-assisted work by non-experts. Please do not cite it as a new result, and please do not contact researchers in the field about it.

Code and certificates for a computer-assisted proof of the following statements.

**Theorem 1.** Let K be the fixed point of Keränen's 85-uniform abelian-square-free substitution g₈₅ (letters written 0, 1, 2, 3). Every nonzero vector v ∈ Z⁴ with coordinate sum 0 is the difference P(x) − P(y) of the Parikh vectors of two adjacent factors x, y of K with |x| = |y|.

**Corollary 2.** For every map w from {0, 1, 2, 3} to Z, the word w(K) contains an additive square (two adjacent blocks of equal length and equal sum).

**Corollary 3.** For real weights w, w(K) avoids additive squares if and only if no nonzero zero-sum integer vector is orthogonal to w.

Context: Gabrić and Shallit (arXiv:2611.24441, Nov 2026) constructed an infinite additive-square-free word over five integers. In the version of 12 December 2026 they announce that they have found a four-letter construction, with details forthcoming; if confirmed, the four-integer question is settled and the result here is only a remark about one particular word. Corollary 2 shows that no letter-to-letter weighting of Keränen's word gives four.

## Proof outline

1. **Lifting lemma.** If positions (i, j, k) of K have difference Δ = 2C(j) − C(i) − C(k) (C = Parikh vector of the prefix) and cut letters (a, b, c), then (85i+s₁, 85j+s₂, 85k+s₃) has difference MΔ + 2Q_{s₂}(b) − Q_{s₁}(a) − Q_{s₃}(c), where M is the substitution matrix. Pairs whose gaps differ by one are tracked as well (sum of Δ in {−1, 0, 1}).
2. **Finite closure.** A table F of contexts per residue class of Z⁴/MZ⁴ (1,533 classes × 64 contexts) satisfies a closure condition, so every difference of norm > 50 reduces to a strictly shorter one (M is normal with |eigenvalues| ≥ 7 off the all-ones direction; corrections have norm ≤ 48.15).
3. **Certified base.** All 785,546 differences of norm ≤ 50 are realised, with a certificate record for each (vector, context) pair.

## Reproduce

Requirements: gcc, Python 3, numpy. Run `./run_all.sh` (about 7 minutes on 2 cores). It writes everything into `work/` and finally compares the recomputed fixed point and base table with the files in `data/`.

| Script | Role | Independent of |
| --- | --- | --- |
| `src/test_lemma.py` | 2,000,000 random lifts vs an explicitly generated 25.5M-letter prefix | the lemma's derivation |
| `src/liftc.c` | builds the base table and the 50,222,488-record certificate (800 MB, not stored) | — |
| `src/check_cert.py` | re-checks every certificate record from scratch | `liftc.c` |
| `src/fix3.py` | computes the greatest fixed point F | — |
| `src/verify_fix.py` | re-verifies base and closure conditions with a different class representation (one functional mod 43,435) | `fix3.py` |
| `src/e2e.py`, `src/e2e_rand.py` | rebuild explicit positions of additive squares and check them with an exact prefix function | the tables |
| `src/kw.c`, `src/g4.c` | exploratory tools (first square for given weights; exhaustive g(T)) | — |

`data/explicit_squares.json` lists explicit additive squares, e.g. for weights (0, 1, 10⁶, 10¹²) the blocks starting at position 51,559,059,197,205,317 with half-length 131,960,524,788,783.

## Status

Already known to specialists (see the note at the top); not peer reviewed and not intended for publication as a mathematical result. Theorem 1 and Corollary 2 are proved in Lean 4 in `lean/` with no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`): every finite check runs in Lean's kernel. The Lean project follows the layout of the Palomar registry; see `lean/README.md`. See also `AI_USE.md`.

## License

Code: MIT (see `LICENSE`). Data: CC BY 4.0.
