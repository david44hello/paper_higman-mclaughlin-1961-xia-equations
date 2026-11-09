# AUDIT_NOTES — the Lean proof of "Xia's equations for the Higman–McLaughlin (1961) conjecture: exact solution counts when the norm equation is replaced by its sum"

Every row of `Xia/Paper/Statements.lean` is one of: a printed claim of the paper; one part of a claim with several parts
(plus a row for the printed conjunction); a named step of a printed proof; a coverage row for a number or a sentence of the
text; one of Xia's results proved in our setting (section E); or a weaker form kept and marked SUPERSEDED (section I). These notes record the choices a reader needs to judge that the Lean statements
say what the paper says. `AUDIT.md` lists every row and every printed claim with the status that Lean itself reports.

## 0. Status
- All 161 rows of `Xia/Paper/Statements.lean` are proved. Lean reports only the standard axioms `propext`,
  `Classical.choice`, `Quot.sound`; the sources contain no `axiom` and no `sorry`. Rows: 154 PROVED, 7 PROVED GIVEN
  (the given hypotheses are named results of Xia, section E), 0 OPEN.
- Printed claims (`CLAIM_MAP.tsv`; a claim counts once, with its strongest proved form): 73 = 63 PROVED + 1 PROVED GIVEN
  (Proposition 6.1, given only Xia's Proposition 1.2) + 9 lines that are not formalized, each with its reason: 7 restate
  cited results, which are quoted, and 2 are computations of the example n = 8 that were checked by computer (section F).
  Not counted, as they make no mathematical claim: the remarks on where hypotheses are used (note N3 in Statements), the
  introduction's account of cited work (Kantor, Feit, Jungnickel and Vedder, K. Thas, Thas and Zagier;
  P10s_main.tex:80-91) and the account of Xia's own heuristic and computations (Table 1), which report results of
  other papers, the Figure 2 caption, which restates Theorems A and B, its scope sentence "No dot is marked as a
  solution: for n>8 none is known" (P10s_main.tex:185), and the
  status and where-used sentences listed in the comment lines of `CLAIM_MAP.tsv`.
- After a build from empty, the built tree was re-checked by seven kernel checks (`scripts/kernel_replay.sh`), all PASS:
  Lean's own checker `leanchecker` (olean replay of the 61 modules that declare constants; the root module `Xia`
  only imports them; on an export of 3790 requested constants and their dependencies, 49817 declaration
  records: PASS, and PASS in paranoid mode) and the independent checkers lean4lean (49814 declarations), nanoda
  (51680 declarations), con-leche (49817 declarations) and con-ron (49817 declarations). The export declares only
  the axioms propext, Quot.sound and Classical.choice. The Lean files in this folder are the ones checked.
- Pointers `file:line`, in `Xia/Paper/Statements.lean`, in the comments of `Xia/Defs` and `Xia/Proofs`, in
  `CLAIM_MAP.tsv` and in these notes, are lines of the TeX sources (P10s_main.tex, s2_xia.tex, ..., s6_primes.tex) of
  version 4.10 of the paper.

## A. The exponent model of the n-th roots of unity
The paper works with functions on `μ_n` (the n-th roots of unity in an algebraically closed field of characteristic r).
Lean indexes them by exponents: for a primitive n-th root `ω` in ANY field `L` (with an algebra map from the coefficient
field), `h k` stands for `ŷ(ω^k)`, `k ∈ ℤ/n`. Dictionary: `ξ^3 ↔ 3k`, `ξ^{-1} ↔ -k`, `-ξ ↔ k + n/2`, `-1 ↔ n/2`, top layer
(elements of order divisible by 2^a) `↔` odd `k`, `μ_m ↔` even `k`, layer 0 (`μ_{n_odd}`) `↔` multiples of `2^a`.
Rows quantify over every such `(L, ω)` (14 rows whose proof needs it require `L` algebraically closed, and then hold for
every algebraically closed such `L`; some rows take `ω` in the coefficient field itself); this is at least as strong as the
paper's single algebraic closure. Characters may take values in any field (Xia uses ℂ_3).
Notation: the Lean docstrings write y^+, y^- (Lean `yPlus`, `yMinus`) for the paper's y^{low}, y^{top} (the lower-layer
and top-layer parts, Remark 2.5), and ŷ^±, R^± likewise.

## B. Route differences (the Lean proof differs from the paper's proof; the statement does not)
- (B1) `prop_4_3_odd`, `thm_6_4_i`, `prop_6_6_i` (no solution for the wrong sign): proved by the direct route
  `S^2 = Σ sgn(s) R(s)` and `S^r = (-1)^σ S` (Frobenius), the argument of Xia's Lemma 3.5, instead of the Fourier route.
- (B2) `thm_6_4_step1` (`-1 ∈ ⟨r⟩ mod 2^a` only if `r ≡ -1`): proved via Euler's criterion and the 2-adic order.
- (B3) Theorem 3.1 (`thm_3_1_bij`): the inverse map is the unique fixed point of one recursion on the transform, which
  packages the paper's step-by-step reconstruction.
- (B4) Section 5's space V: `thm_5_1_d_V` proves "values in F" from (F1) and k ↦ 3k permuting ℤ/n, with no case split over
  the cases A/B/C, and the injectivity from Fourier inversion; `thm_5_1_c_V` gets the image equality from Proposition 2.4
  and `thm_5_1_c_yform`.
- (B5) The example n = 8 (Section 3.2): the paper finds the 16 solutions from the table of ŷ and two cases (θ^4 = ι and
  θ^4 = -ι). Lean proves the conclusions (`ex_n8_norms`, `ex_n8_count`, `ex_n8_all`) by an elementary route: on the 32
  solutions of the norm-free system, `ε := Σ_t y_t` has `ε^2 = 1`, the flip `y ↦ y - ε` is an involution, and `y` and its
  flip never both have `N(y_0) = -1`, so at most 16 solutions have `N(y_0) = -1`; the 8 translates of the plane's vector
  and their negatives are 16 distinct solutions of Xia's system. The table and the two cases are checked by computer
  (section F).

## C. Claims summarized, not given rows
- (C1) Tables 2 and 3 summarize proved statements; they have no separate rows.
- (C2) Numeric instances in the text (Remark 4.4, the bounds after Corollaries 3.5 and 5.2, Table 4) are coverage rows
  (`rem_4_4`, `rem_4_4_N1` ... `rem_4_4_N6`, `link_L1`, `link_L2`, `link_L3`, `link_L3_v190`, `table4_sigma80`).

## D. Section 5: the y-form and the space V
- The y-form rows (explicit maps on solutions, counts, orbit statements) are `thm_5_1_*_yform`, `fig1_caption` and others
  of claim 18. Equations eq:8e-A / eq:8e-B are covered by `sec_5_setup`.
- V is stated as the image of the paper's V under its injective F_3-linear map v ↦ top_v (formal top functions,
  `Xia/Defs/BlockSpace.lean`), T = the shift by m. The paper's block coordinates (V_O, F_q^2, V_O^2) and its formulas for T
  are the row `thm_5_1_c_V_blocks`; these bijections also check the definition. V_O is "an F_3-space of dimension L" (s5_twonorms.tex:32); this is stated as
  |V_O| = 3^L (`sec_5_setup`), which is equivalent for a finite F_3-space.
- In this model "T preserves the ν-datum" (Theorem 5.1(c), s5_twonorms.tex:82) holds by definition; the paper's content (case A: ι_O^{1+q} c_O = 1; case B:
  T preserves x x') is in the formulas of `thm_5_1_c_V_blocks`. "δ_O ∈ F_{q_O} for every t_0" (s5_twonorms.tex:175-177)
  is the row `caseB_delta`.
- Theorem B in V-form, RETIRED (no longer printed; still proved; section I): `thm_B_V`, `thm_B_subst_fibre` (the
  substitution maps a fibre to itself and acts there as T), `thm_B_pow2_V` (the explicit V and T for n = 2^e),
  `thm_B_components`, `thm_B_xia_iff`.
  In `thm_B_xia_iff`, an eigencomponent v_+ ∈ V_+ is "allowed by N(y_0) = -1" when y_0^+ + 𝒴_0(v_+) is an x ∈ F with
  N(x) = -1, where y_0^+ (the lower-layer part of y_0) is constant on the fibre; likewise for v_- and y_1.

## E. Xia's results used as explicit hypotheses (never axioms)
- Row `prop_6_1`: hypotheses `hX12` (Xia's Proposition 1.2, a theorem of Kantor and of Thas and Zagier, which Xia states without proof), `hX41` (Lemma 4.1), `hX35` (Lemma 3.5, r = 5), `hX34b`
  (Theorem 3.4(b), r = 5); the plane is an uninterpreted `Plane : Prop`. Rows `cor_6_5_sign`, `cor_6_5_solvable`,
  `cor_6_5`: hypothesis `hX35r` (Lemma 3.5 for r), tied to a character `χ` of order n. These rows are "PROVED GIVEN
  <hypothesis>", never plain PROVED, and they are superseded (section I).
- Xia's Lemma 3.5 in our setting (8 | n) is PROVED in Lean (`xia_lemma_3_5`), so `cor_6_5_sign_uncond` and
  `cor_6_5_solvable_uncond` carry no Xia hypothesis. Caveat: Xia's Lemma 3.5 as stated (only "m even"; Xia's m is the order of the
  character, our n) is false for m ≡ 2 (mod 4) (m = 2, q = 5, r = 3 gives χ(3) = (3/5) = -1, σ odd, but (-5/3) = +1); every use here has 8 | n.
- Xia's Lemma 4.1 in our instance (n = 2^e, e ≥ 3 odd) is PROVED (`xia_lemma_4_1`): n ≡ 2 (mod 3) is elementary, and
  "2 ∈ H_{p,n}" is Hall's first multiplier theorem for the multiplier 2 and λ = 1, proved by counting.
- Xia's Theorem 3.4(b) in our instance is PROVED (`xia_thm_3_4b`): y_t = n·(Gauss period over a coset of ker χ) in a field
  of characteristic 5; the fourth equation is Salié's evaluation of a quadratic Kloosterman sum. Hence
  `prop_6_1_from_diffset` (from the planar difference set onwards, no Xia hypothesis) and `prop_6_1_X12` (it composed
  with `hX12`).
- Xia's Proposition 1.2 (a theorem of Kantor and of Thas and Zagier, which Xia states without proof) stays a hypothesis: it rests on Kantor's classification of flag-transitive planes (which uses the
  classification of finite simple groups) and on Thas and Zagier; `Plane` is uninterpreted.
- Xia's σ (fixed in the proof of Theorem 1.3 of Xia's paper, χ(3) = ϖ^σ) enters only as binders: `lem_2_2_sigma`, `sigma_of_n`
  ("this σ, Xia's shift of the introduction, is determined by n"), `table4_sigma80` (σ = 10 for n = 80).

## F. Cited, not formalized
- Theorem 2.1 = Xia's Theorem 1.3(b) (a plane gives a solution of the system, with n in Xia's range): about projective
  planes, which are not in Lean's library. Census lines 1 and S2c (s2_xia.tex:25-28)
  restate it. No row assumes it.
- "A counterexample needs n ≥ 2·10^11" (Table 4 caption; Thas and Zagier): census line L3c. Where the paper uses this bound
  (e ≥ 3^8 in the introduction, row `intro_e_pow3`), `n ≥ 2·10^11` is a hypothesis of the row.
- Remark 1.1 (P10s_main.tex:197-203), its account of the published proofs of Feit and of Ho and Pott and of the result of
  Gordon, Mills and Welch: census line R11c. Its arithmetic (e a power of 3, e ≥ 3^8) is row `intro_e_pow3` (line I4).
- Section 2.2 and the introduction: "Xia's unknowns y_s are the reductions of nη_s modulo a prime" above 3
  (s2_xia.tex:79-80; P10s_main.tex:109-110; Section 2.3 of Xia's paper): census line R25c. That ŷ is then the reduction
  of n times the Gauss sums (s2_xia.tex:80-81) is row `rem_2_5_gauss` (line R25g).
- The reflection law and the product law for Gauss sums (s2_xia.tex:84-88) are Xia's Lemma 2.1 (the duplication case
  of the Hasse-Davenport product formula): census line S22l, cited. The Frobenius law (s2_xia.tex:83) is proved in the
  text (:87) and is a step of line S22o. No row needs these laws: rows `origin_xia_system` and `aux_primes_nf` reach the same equations through Gauss
  periods and Salie's evaluation (as `xia_thm_3_4b` does).
- Xia's Theorem 3.4(b) in characteristic r, applied when a plane exists (s6_primes.tex:136-139; P10s_main.tex:280):
  census line X34r. Lean proves two instances: r = 5, n = 2^e (row `xia_thm_3_4b`, inside Proposition 6.1, given Xia's
  Proposition 1.2) and r = 3, n ≡ 8 (mod 24) (row `origin_xia_system`, given p prime and the difference set).

Checked by computer, not formalized: the table of ŷ for n = 8 with its examples (s3_pow2.tex:111-125, census line N8T) and
the two cases θ^4 = ±ι with "N(y_0) = -1 iff S ŷ(1) θ^4 = -ι" (s3_pow2.tex:127-145, line N8K). The two independent programs
(Python 3) and their outputs are in `checks/n8/`: in that folder run `python3 n8_bruteforce.py` (needs sympy) and
`python3 n8_details.py` (the first program), and `python3 n8_check.py --run` and `python3 n8_text_check.py` (the second);
each prints the text of its `*_out.txt` file. What the paper concludes from these computations is proved (route B5).

## G. Unused or stronger-than-needed hypotheses (statements kept as printed; never false)
`caseAB_even` (uses only 8 | n), `thm_6_2_sets` (`heo` unused), `thm_6_4_step3` (`hodd` unused), `intro_conic_not_product`
(`heo` unused), `thm_4_1_step2` (`hodd`), `sec_6_3_fourier` (the `r ∤ p` part of `hr`, `hodd`), `xia_lemma_3_5`,
`sec_5_blocks_minimal` (`hodd`), `fig1_caption_sign` (`hy`: the points of a fibre already solve the norm-free system),
`rem_2_5_gauss` (`hξ`: the identity holds for every `ξ`).

## H. Claims added between the first formalized text (v1.70) and the final text
New rows: `thm_B_subst_fibre`, `thm_B_pow2_V`, `thm_B_components`, `thm_B_xia_iff`, `intro_e_pow3`, `sigma_of_n`,
`table4_sigma80`, `cor_3_5_fibre` (Corollary 3.5(ii): "above each triple (ν, S, ŷ(1)), that is, in each fibre of
Theorem B"), `thm_6_4_r3` (remark after Theorem 6.4: for r = 3 and σ_r a divisor of n, the system in characteristic 3
is the norm-free system with shift σ_r), `fig2_layers` (the caption of Figure 3: the layers of μ_80, its ten top orbits, five
pairs and three blocks), `intro_planar_H7` (H = {1, 2, 4} in F_7), `intro_sigma_order` (n/σ is the order of 3 in F_p^×/H),
`intro_norm_layers` (after Theorem B: Nm(y_j) is the square of the lower-layer part of y_j minus the square of its top-layer
part, and the lower-layer parts are constant on a fibre; stated for every n ≡ 8 (mod 24) with σ = 2), and earlier
`rem_4_4_v190`, `link_L3_v190`, `link_L1` (n = 128). All other edits were wording; no earlier row's statement changed (up to v4.00; for v4.10 see section L).

## I. Superseded rows (kept)
Each docstring starts "SUPERSEDED by ...": `prop_6_1`, `prop_6_1_noX35`, `prop_6_1_X12_X34b` (superseded by `prop_6_1_X12`
and `prop_6_1_from_diffset`), and `cor_6_5_sign`, `cor_6_5_solvable`, `cor_6_5` (superseded by `cor_6_5_sign_uncond`,
`cor_6_5_solvable_uncond`). They are kept so that every form the paper's argument passes through stays checked.
RETIRED rows (no longer printed; still proved): each docstring says "RETIRED" and names the census line where the row
is listed as SUPPORT: `xia_sub_nf` (SNF); `thm_B_V`, `thm_B_subst_fibre`, `thm_B_components`, `thm_B_xia_iff`,
`fig1_caption`, `fig1_caption_sign` (B); `thm_B_pow2_V` (S3T); `intro_conic_not_product` (11); `sec_4_not_all_complete`
(14); `fibre_not_linear`, `sec_5_top_inv`, `thm_5_1_d_yform` (18); `thm_5_1_d_V` (18V). Earlier versions of the paper
printed their sentences (Theorem B in V-form, Theorem 5.1(d), the last sentence of Theorem A, Sections 4 and 5).

## J. Build hygiene
The build prints one warning: Lake's notice that `Xia/Defs/System.lean` imports Mathlib without the `module` keyword (kept:
the module system would make declarations private by default). Linter switches: `linter.unusedSectionVars false` in 25
files and `linter.unusedVariables false` in 2; no other `set_option` (no trust or debug option) anywhere.

## K. Claims added in v4.00 (the readability rewrite)
New rows: `sec_2_3_layers` (the layers of μ_n; squaring maps each layer above the bottom one onto the layer below),
`sec_5_blocks_minimal` (a block is the smallest union of top orbits closed under ξ ↦ ξ^{-1} and ξ ↦ -ξ),
`sec_3_3_T_subst` (for n = 2^e, e ≥ 4, the involution T comes from the substitution of Theorem B),
`sec_4_not_all_complete` (when n_odd > 1 not every choice of top values can be completed), `sec_5_top_inv` (the top
values on O^{-1} are -1 times the inverses of those on O), `intro_count_pow2` (for n = 2^e the count is 4(3^{n/4}-1) for
every even σ), `fig1_caption_sign` (each norm condition fixes its component up to sign), `rem_2_5_gauss` (ŷ is n times the
Gauss sums, in the characteristic-3 model of Section 2.2), and the rows of the example n = 8 (Section 3.2): `ex_n8_H`,
`ex_n8_plane`, `ex_n8_symm`, `ex_n8_count`, `ex_n8_all`, `ex_n8_norms`, `ex_n8_fibres`. The rows `ex_n8_plane` and
`ex_n8_all` assume the setting of Section 2.2 (a character χ of order 8 on F_73 with χ(3) = ϖ^2, a primitive 73rd root
of unity ζ in a field of characteristic 3 into which F_81 embeds); the row `ex_n8_setting_nonempty` shows that this
setting exists (in F_{3^12}), so these rows are not vacuous. No earlier row's statement changed.

## L. v4.10 (statements reworded)
New rows, in `Xia/Proofs/V410.lean`: `cor_6_5_sign_chain` (Corollary 6.5: (-1)^{σ_r} = ((-1)^{n/2}p/r) = (p/r)),
`xia_lemma_3_5_four` (the same for every n with 4 | n, as the proof of Corollary 6.5 says, s6_primes.tex:169),
`xia_sub_nf_even` (for every even n with n ≡ 2 (mod 3), every solution of Xia's system solves the norm-free system;
P10s_main.tex:133-134, s2_xia.tex:141) and `fig2_n32` (Figure 2: for n = 32, 26 240 solutions in 320 fibres of 82,
at most 1 280 of them solving Xia's system). Theorems A and B, Lemma 2.2, Theorem 3.4, Corollaries 3.5, 4.2 and 6.5
and Theorem 5.1 were reworded: Theorem B no longer speaks of V, Theorem 5.1 lost its part (d) and Theorem A its last
sentence. Rows whose sentences are no longer printed are kept and marked RETIRED (section I). Two statements were
cut to the printed results: `thm_A` (without the former last sentence) and `cor_4_2` (without "NF(n) is not
empty", which is Theorem A). Every other row's statement is unchanged; the rows quote the new words. `sec_5_blocks_minimal` covers the grouping of the top orbits
into blocks (P10s_main.tex:248-250); its minimality part is proved but no longer printed.
Section 2.2, in `Xia/Proofs/Origin.lean`: `origin_xia_system` (the plane's own prime: from Section 2.2's printed setting,
p = n^2+n+1 prime and H a planar difference set, the reductions of nη_s solve Xia's system with shift σ; 2 ∈ H is
proved inside, by Hall's multiplier theorem) and `aux_primes_nf` (a prime p' ≡ 1 (mod 3n) whose subgroup H' of index n has
odd order and contains 2: the reductions of n times its Gauss periods solve the norm-free system with shift σ',
a divisor of n for a suitable ϖ; stated for 8 | n and 3 ∤ n, Theorem A's setting). Census lines S22o, S22a
(PROVED) and S22l (the Gauss-sum laws, cited).
