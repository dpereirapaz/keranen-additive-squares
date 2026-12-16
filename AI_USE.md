# Statement of AI use

The choice of problem, the computations, the proof and the accompanying draft were produced with Claude (Anthropic) under the direction of the author, who takes responsibility for the content.

Safeguards applied:

- Every finite step of the proof is produced by one program and re-checked by a separately written program (see the table in `README.md`). Negative controls (deliberately corrupted inputs) are detected by the verifiers.
- The lifting lemma was additionally tested on 2,000,000 random instances against an explicitly generated prefix of the word.
- References in the draft were checked against the original papers, except two cited as they appear in the bibliographies of later papers (stated in the draft).
- Theorem 1 and Corollary 2 are formalised in Lean 4 (`lean/`) with no `sorry`. The eight finite checks are evaluated by compiled code (`native_decide`), which adds trust in the Lean compiler. A kernel-only check of the same checkers has not been run. The Lean code was also written with AI assistance; its statements (`Realised`, `every_difference`, `additive_square`) are short and should be read by a human.
