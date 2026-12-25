<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000032](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000032&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_higman-mclaughlin-1961-xia-equations/
<!-- LIVE-LINKS-END -->

# Xia's equations for the Higman–McLaughlin (1961) conjecture: exact solution counts when the norm equation is replaced by its sum

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_higman-mclaughlin-1961-xia-equations/

Theorem numbers as in version 5 of the paper.

Lean 4 source: https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32).

28 compared statements in `RegistryChallenge.lean` are proved unconditionally in the solution library (zero `sorry`s outside the 28 intentional challenge stubs in `RegistryChallenge.lean`) using only Lean's three standard axioms, without custom axioms or external mathematical hypotheses. They cover Theorems A, B, and C, Lemma 2.2, Theorems 3.1, 3.4, 4.1, 6.2, and 6.4, the Theorem B (`n ≡ 8 mod 24`, `σ = 2`) specialization of Theorem 5.1, Corollaries 3.2, 3.5, 4.2, 5.2, 6.3, and 6.5, and Propositions 4.3, 6.1 (from the planar difference set `H_{p,n}` onwards, including Lean proofs of Xia's Lemma 3.5, Lemma 4.1, and Theorem 3.4(b) in the required instances), and 6.6. Cited background reductions from finite projective planes (Theorem 2.1 / Xia Theorem 1.3(b), Xia Proposition 1.2, Kantor, and Thas–Zagier) are quoted in the paper and not formalized in Lean, and both the Higman–McLaughlin (1961) conjecture and Xia's conjecture remain open. The full companion library in `Xia/Paper/Statements.lean` covers 139 checked statements (132 unconditional — including the full `8 ∣ n, 3 ∤ n` Theorem 5.1 with exact fibre size `Φ` and exact nonempty fibre count — plus 7 conditional rows: 1 remaining plane-to-system proposition conditional on Xia's Proposition 1.2 and 6 superseded intermediate versions). See [the proof guide](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for details.

## How to verify

Install [elan](https://lean-lang.org/install/), Git, Bash, Python 3, ripgrep, and GNU coreutils. From this directory run:

```sh
./check.sh
```

Or to check the frozen manifest, build `Xia`, `RegistryChallenge`, and `RegistrySolution`, and run the source scan and audit directly (after fetching the Mathlib cache with `lake exe cache get`):

```sh
bash scripts/check.sh --final
```

On success the last line reads `PASS (final): project builds; source policy passes; the only gaps are the listed OPEN rows.`

To verify all 28 compared statements independently with `lake comparator`:

```sh
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
