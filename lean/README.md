# Xia's equations for the Higman–McLaughlin (1961) conjecture: exact solution counts when the norm equation is replaced by its sum — Lean 4 proof

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations).

This folder is a Lean 4 proof of the paper's results.

## Directions to Reproduce

Install Git, Lean (https://lean-lang.org/install/), Python 3 and ripgrep, then run:

```bash
git clone --branch v4.10 --single-branch https://github.com/david44hello/paper_higman-mclaughlin-1961-xia-equations.git
cd paper_higman-mclaughlin-1961-xia-equations/lean
./check.sh
```

Its last lines look like:

```
FINAL GATE PASS: placeholders only as whole bodies of the 0 listed OPEN rows; every other row PROVED or PROVED GIVEN; per-printed-claim table present.
PASS (final): project builds; source policy passes; the only gaps are the listed OPEN rows.
```

The Lean proof of Proposition 6.1 takes Xia's Proposition 1.2 (a theorem of Kantor and of Thas and Zagier, which Xia states without proof; projective planes are not in Lean's library) as a stated hypothesis. Xia's Theorem 3.4(b), Lemma 3.5 and Lemma 4.1, in the cases that proof uses, are proved in Lean (`xia_thm_3_4b`, `xia_lemma_3_5`, `xia_lemma_4_1`), not assumed. The paper's statements that are not formalized are listed, each with its reason, in [AUDIT.md](AUDIT.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
