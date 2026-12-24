# What to read — Lean 4 formalization for Xia's equations (version 5)

This directory contains the Lean 4 (v4.35.0 + Mathlib v4.35.0) formalization of version 5 of
*"Xia's equations for the Higman–McLaughlin (1961) conjecture: exact solution counts when the norm equation is replaced by its sum"*.

The Lean theorem signatures in `RegistryChallenge.lean` specify all hypotheses. Comments elsewhere in the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Key files

- **`RegistryChallenge.lean`** — Self-contained challenge module (under 1,000 lines, imports only `Mathlib`) containing all definitions needed to state the 28 compared theorems (copied verbatim from `Xia/Defs/System.lean`, re-exported via `Xia/Defs/{Fourier,Decoupling,Symmetry,BlockSpace,DiffSet}.lean`, retaining helper definitions `fibreSize` and `lowerData`) together with the 28 intentional `by sorry` theorem stubs in `namespace Xia.Paper`.
- **`RegistrySolution.lean`** — Entry point importing the full `Xia` proof library; `comparator.json` checks all 28 declarations in `RegistrySolution` against `RegistryChallenge` with `lake comparator --config=comparator.json` (`permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`).
- **`FROZEN_STATEMENTS_SHA256SUMS`** — SHA-256 checksum of `RegistryChallenge.lean`.
- **`PrintAxioms.lean`** — `#print axioms` probe for all 28 compared statements.
- **`formalization.yaml`** — Structured Palomar metadata and paper-to-Lean alignment table.
- **`Xia/Defs/`** — Definitions of Xia's equations, norm-free systems, finite-field DFT, top-layer Frobenius orbits and blocks, `n = 2^e` decoupling maps, lower-layer fibres, formal top-function spaces `Vfib`, and planar difference sets.
- **`Xia/Paper/Statements.lean`** — All 139 checked declarations (132 unconditional, including the full `8 ∣ n, 3 ∤ n` Theorem 5.1 with exact fibre size `Φ` and exact nonempty fibre count, existence of `ξ_0`, the normalized product `4 Q ∏_i (1 - 3^{-L_i})`, triple-equality fibre characterization, and constancy of lower-layer parts; plus 7 conditional rows consisting of 1 remaining plane-to-system proposition conditional on Xia's Proposition 1.2 and 6 superseded intermediate versions).
- **`Xia/Proofs/`** — Complete proofs with zero `sorry`s and zero custom axioms.
- **`AUDIT.md`**, **`AUDIT_NOTES.md`**, **`CLAIM_MAP.tsv`**, **`CLAIMS.json`** — Complete claim-by-claim map and modelling notes (including the exponent model of `μ_n` via `ZMod n` and mapping of split-section file comments to consolidated version 5).

## Scope note

All 28 compared statements are proved unconditionally in the solution library from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`); they cover Theorems A, B, and C, Lemma 2.2, Theorems 3.1, 3.4, 4.1, 6.2, and 6.4, the Theorem B (`n ≡ 8 mod 24`, `σ = 2`) specialization of Theorem 5.1, Corollaries 3.2, 3.5, 4.2, 5.2, 6.3, and 6.5, and Propositions 4.3, 6.1 (from the planar difference set `H_{p,n}` onwards, `Xia.Paper.prop_6_1_from_diffset`), and 6.6, with Lean proofs of Xia's Lemma 3.5, Lemma 4.1, and Theorem 3.4(b) in the required instances. Cited background reductions from finite projective planes (Theorem 2.1 / Xia Theorem 1.3(b), Xia Proposition 1.2, Kantor, and Thas–Zagier) are not formalized in Lean. Both the Higman–McLaughlin (1961) conjecture and Xia's conjecture remain open. Note that `scripts/check.sh --final` builds and audits the project; run `lake comparator --config=comparator.json` separately to execute Comparator.
