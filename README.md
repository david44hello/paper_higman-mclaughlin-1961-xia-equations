# Xia's equations for the Higman–McLaughlin (1961) conjecture: exact solution counts when the norm equation is replaced by its sum

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v5  
**Permanent record:** https://mathpreprints.org/JOYBA.CYBAC  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25551817  
**Hexagon Math:** https://hexagonmath.org/2611.00915  
**Focused Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23874481  
**Expanded Version (with further results):** https://doi.org/10.5281/zenodo.23609692  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/main/timestamps

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 28 compared statements in `lean/RegistryChallenge.lean` (Theorems A, B, and C, Lemma 2.2, Theorems 3.1, 3.4, 4.1, 6.2, and 6.4, the `n ≡ 8 (mod 24)`, `σ = 2` specialization of Theorem 5.1, Corollaries 3.2, 3.5, 4.2, 5.2, 6.3, and 6.5, and Propositions 4.3, 6.1 from the planar difference set onwards, and 6.6) are proved unconditionally using only Lean's three standard axioms, without custom axioms or external mathematical hypotheses. The full companion library in `lean/Xia/Paper/Statements.lean` covers 139 audited statements: 132 proved unconditionally (including the full `8 ∣ n, 3 ∤ n` Theorem 5.1) and 7 proved from cited results passed as theorem inputs (the projective-plane-to-system version of Proposition 6.1, proved from Xia's Proposition 1.2 passed as a theorem input, not formalized in Lean and not a custom Lean axiom, plus 6 superseded intermediate versions whose extra cited hypotheses have Lean proofs in the required instances). Cited background reductions from finite projective planes (Theorem 2.1 / Xia Theorem 1.3(b), Xia Proposition 1.2, Kantor, and Thas–Zagier) are quoted in the paper and not formalized in Lean, and both the Higman–McLaughlin (1961) conjecture and Xia's conjecture remain open.

Theorem numbers as in version 5 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000032&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_higman-mclaughlin-1961-xia-equations/

## What is in this repository

- `paper/Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5.pdf` — Focused preprint (v5, 24 pages; mathematics unchanged from v4.20; cites proof tag `v3.71`).
- `paper/Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v5.tex` — Complete standalone LaTeX source (with `.bbl` inlined).
- [`lean/`](lean/) — Lean 4 formalization on `main` (registered at tag [`v5.01`](https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v5.01/lean); existing tags `v3.70`, `v3.71`, `v4.10`, `v4.21`, and `v5` preserved untouched; focused preprint `v5` cites earlier proof tag `v3.71`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4.21`** — [`timestamps/v4.21/TIMESTAMP_PROOF.md`](timestamps/v4.21/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4.21/SHA256SUMS.txt`](timestamps/v4.21/SHA256SUMS.txt) (72 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 22:37:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:37:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981278** (`2026-12-23 05:17:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
