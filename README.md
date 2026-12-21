# Xia's equations for the Higman–McLaughlin (1961) conjecture: exact solution counts when the norm equation is replaced by its sum

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version (Focused Preprint):** v4.21 (December 20, 2026; Lean wording standardized, mathematics and cited `v3.71` proof unchanged; `lean/` and existing tags `v3.70`, `v3.71`, `v4.10` unchanged)  
**First Version:** November 4, 2026 (v3.70, November 5, 2026, 03:34 UTC; v4.20, November 23, 2026, 10:35 UTC)  
**Focused Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.23874481](https://doi.org/10.5281/zenodo.23874481)  
**Focused Preprint (Zenodo, v4.21):** [https://doi.org/10.5281/zenodo.25465017](https://doi.org/10.5281/zenodo.25465017)  
**Prior Zenodo Editions:** [v4.20](https://doi.org/10.5281/zenodo.24461814) · [v3.70](https://doi.org/10.5281/zenodo.23874482)  
**Expanded Version (with further results):** [https://doi.org/10.5281/zenodo.23609692](https://doi.org/10.5281/zenodo.23609692)  
**Lean 4 Formalization for Focused Preprint `v4.21` (tag `v3.71`, commit `ffdf908f`, 69 files):** [https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v3.71/lean](https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v3.71/lean)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/main/timestamps](https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/main/timestamps)

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described next, checked with lake comparator using nanoda 0.4.32.

- **Lean source for focused preprint `v4.21` (tag `v3.71`, commit `ffdf908f`, 69 files; distinct from the census at tag `v4.10`):** [https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v3.71/lean](https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/v3.71/lean)
- **Details:** Fifty of the 55 printed claims (including Theorems A, B, and C and Corollary 6.5) are proved outright in Lean 4 using only Lean's three standard axioms (zero custom axioms); Proposition 6.1 takes Xia's Proposition 1.2 as its sole external hypothesis; the remaining four rows restate cited literature, and both the Higman–McLaughlin and Xia conjectures remain open. On tag `v3.71`, the standalone `lake comparator` check using `nanoda 0.4.32` covers 139 selected statements from the archived comparison roster (distinct from the 55 printed claims and from the separate `v4.10` census).

## What is in this repository

- `paper/Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v4.21.pdf` — Focused preprint (v4.21, 24 pages; mathematics unchanged from v4.20; cites proof tag `v3.71`).
- `paper/Goel_Xia_equations_Higman-McLaughlin_1961_exact_counts_v4.21.tex` — Complete standalone LaTeX source (with `.bbl` inlined).
- [`lean/`](lean/) — Lean 4 formalization on `main` (existing tags `v3.70`, `v3.71`, and `v4.10` preserved untouched; focused preprint `v4.21` cites proof tag `v3.71`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4.21`** — [`timestamps/v4.21/TIMESTAMP_PROOF.md`](timestamps/v4.21/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4.21/SHA256SUMS.txt`](timestamps/v4.21/SHA256SUMS.txt) (72 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 22:37:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
