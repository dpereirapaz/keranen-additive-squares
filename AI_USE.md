# Statement of AI use

The choice of problem, the computations, the proof and the accompanying draft were produced with Claude (Anthropic) under the direction of the author, who takes responsibility for the content.

Safeguards applied:

- Every finite step of the proof is produced by one program and re-checked by a separately written program (see the table in `README.md`). Negative controls (deliberately corrupted inputs) are detected by the verifiers.
- The lifting lemma was additionally tested on 2,000,000 random instances against an explicitly generated prefix of the word.
- References in the draft were checked against the original papers, except two cited as they appear in the bibliographies of later papers (stated in the draft).
- Novelty was not established by these safeguards, and could not be: a web search found no prior statement of the result. In December 2026 a specialist told us that the result was already known but unpublished. Machine checking establishes correctness only; whether a result is new or significant requires people who know the field.
- Theorem 1 and Corollary 2 are formalised in Lean 4 (`lean/`) with no `sorry`, using only Lean's standard axioms; the finite certificate is checked by Lean's kernel. The Lean code was also written with AI assistance; its statements (`Challenge.lean`: `Realised`, `every_difference`, `additive_square`) are short and should be read by a human.
