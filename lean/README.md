<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_higman-mclaughlin-1961-xia-equations/
<!-- LIVE-LINKS-END -->

# Xia's equations for the Higman–McLaughlin (1961) conjecture: exact counts and the two norm conditions — Lean 4 proof

The paper: https://doi.org/10.5281/zenodo.23874482

This folder is a Lean 4 proof of the paper's results.

## Directions to Reproduce

Install Git, Lean (https://lean-lang.org/install/), Python 3 and ripgrep, then run:

```bash
git clone --branch v3.71 --single-branch https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations.git
cd paper_higman-mclaughlin-1961-xia-equations/lean
./check.sh
```

Its last lines look like:

```
FINAL GATE PASS: placeholders only as whole bodies of the 0 listed OPEN rows; every other row PROVED or PROVED GIVEN; per-printed-claim table present.
PASS (final): project builds; source policy passes; the only gaps are the listed OPEN rows.
```

The Lean proof of Proposition 6.1 takes Xia's Proposition 1.2 (projective planes, not in Lean's library) as a stated hypothesis; Theorem 2.1 (Xia) and a bound of Thas and Zagier, which the paper cites, are quoted, not formalized; [AUDIT.md](AUDIT.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md) name them.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
