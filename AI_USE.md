# Statement of AI use

The choice of problem, the computations, the proof and the accompanying draft were produced with Claude (Anthropic) under the direction of the author, who takes responsibility for the content.

Safeguards applied:

- Every finite step of the proof is produced by one program and re-checked by a separately written program (see the table in `README.md`). Negative controls (deliberately corrupted inputs) are detected by the verifiers.
- The lifting lemma was additionally tested on 2,000,000 random instances against an explicitly generated prefix of the word.
- References in the draft were checked against the original papers, except two cited as they appear in the bibliographies of later papers (stated in the draft).
- Formalisation in Lean 4 is in progress (`lean/`): the lifting lemma, the contraction bound and the derivation of Corollary 2 from Theorem 1 are machine-checked; the finite part of Theorem 1 is not yet.
