# Review of the paired-return counterexample paper

## Sharing edition · 17 December 2026

[PDF](../output/pdf/paired-return.pdf) · [LaTeX](../paper/paired-return.tex) · [Source review](../notes/paired-return-prior-work.md) · [Original article review](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/7f47417fe8610a60afa7d3e9ba9dace71966884b/reviews/paired-return-paper.md)

Section 6 now credits Song's sort-preservation criterion, distinguishes the semi-full abstraction rule, records Ruiz Jiménez's objection to the substitution sketch and distinguishes the ICALP and ENTCS left rules. The paper preserves the traditional abstraction premise and makes no claim of priority. The proof and replay sources are unchanged. The links in the PDF use [7f47417](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/7f47417fe8610a60afa7d3e9ba9dace71966884b), which includes the revised source review.

* Both Lean 4.33.1 replays rebuilt their ten imports. Seven reports for the product and three for the shorter witness list only `propext` and `Quot.sound`. The import and input hashes match Section 7.
* The managed build and the standalone Tectonic 0.17.0 build in an empty directory produced identical 18-page PDFs. The log contains four underfull boxes, with no overfull boxes, missing characters or unresolved references. The rendered pages and the 22 distinct repository files linked from the PDF were checked, including line ranges.
* LaTeX SHA-256 `dea05d5a5b658ea72174b7ca079580776cad58e9f227f6855de61b38f67d696d`
* PDF SHA-256 `9d45fbf3e120487d79c181fb4ff5f67afca61105f3dd68867edde720ba8f1b65`

## Original review · 16 December 2026

The following report and file hashes describe the [first edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/fd05a35d2cdf6f746ec6de97e7449e3fdca50b50). The review of the mathematical argument still applies. The revised survey supersedes the earlier account of access to Song.

16 December 2026 · [Issue 145](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/145) · [Issue 139](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139) · [Prior work (#144)](../notes/paired-return-prior-work.md) · [Paper (PDF)](../output/pdf/paired-return.pdf) · [LaTeX](../paper/paired-return.tex) · [Historical audit](paired-return-audit.md) · [Simplification audit](paired-return-simplification.md)

## Scope and proof baseline

This review covers the self-contained 18-page LaTeX article [paper/paired-return.tex](../paper/paired-return.tex) and its compiled PDF [output/pdf/paired-return.pdf](../output/pdf/paired-return.pdf), presenting the paired-return counterexample to historical expansion postponement in the one-sort pure type system $\lambda\st$ (`★ : ★`, `(★, ★, ★)`) under the traditional abstraction rule. All repository citations inside the paper are pinned to commit `3166447bbe873225a4952e55d773c448a53fa4cc` (whose Lean and experiment files are unchanged from the integrated counterexample baseline `2f9a405`).

Excluded from Theorem 2 by design: unreviewed draft extensions (archived normal-product notes and downstream equivalence consequences `C088`/`C089`/`C092`), journal/preprint submission, and scholarly priority claims (several historical full texts remain gated; see [notes/paired-return-prior-work.md](../notes/paired-return-prior-work.md)).

## Clean-room mathematical reconstruction (before Lean)

A read-only mathematical reviewer read **only** Draft 1 of `paper/paired-return.tex`, without opening any Lean file, proof note, experiment script, or earlier review. The reviewer independently reconstructed:

- the traditional PTS rules ($\D$ and $\R$), the distinction between historical expansion postponement (Definition 1, eq. (1)–(2)), Adams's printed rule, and Barthe's / Siles's modified abstraction rules;
- the two-column family shorthand (`Fam`, `El`, $\Pihat$, $\lamhat$, $\rarrow$) and the finite closed terms $U, \tau, \Omega, \Delta, C, H, C^\top, H^\top, M_0, M, Z$;
- the ordinary typings $\emptyset\D M_0\ty\st$, $\emptyset\D M\ty\st$, $\emptyset\D Z\ty M$ and the six head contractions $M_0\red M$;
- the tracking invariant $\Track$, relaxed trees $\mathcal{T}$, wrapper invariance of six-product tracking under $(\cdot)^+$ and $S$, the infinite alternating series $(F_j)$, and strong induction on relaxed-tree size through the product premise of `(tr-abs)`.

The clean-room reader confirmed that the core mathematical argument is sound and raised **16 objections on Draft 1** (2 critical, 4 moderate, 10 minor). Every objection was fixed in Draft 2:

### Critical objections resolved
1. **Unproved $\emptyset\R M_0\ty\st$ in the on-paper claim.** Draft 1 stated $\emptyset\R M_0\ty\st$ in Theorem 2(1) and claimed Sections 2–5 proved all of Theorem 2 on paper, whereas Section 3 proved $\emptyset\D M_0\ty\st$ and delegated $\emptyset\R M_0\ty\st$ to Lean. *Fix:* Theorem 2(1), the abstract, Remark 9, and Section 5 now state $\emptyset\D M_0\ty\st$ as the paper-proved result and demarcate $\emptyset\R M_0\ty\st$ (`SeedProof.checked`) as a Lean-certified strengthening.
2. **Unproved $\emptyset\Rchk M_0\ty\st$ and missing WSR definition.** Draft 1 asserted $\emptyset\Rchk M_0\ty\st$ in Corollary 3(2) without proof or Lean check and did not define weak subject reduction (WSR). *Fix:* Section 1 now explicitly defines WSR for both $\R$ and $\Rchk$; Corollary 3(2) removes the unproved $\Rchk$ seed assertion, deduces WSR failure for both $\R$ and $\Rchk$ on paper via Pollack's Lemma 4.12, and restricts the direct closed WSR witness $M_0\red M$ (using Lean-certified $\emptyset\R M_0\ty\st$) to $\R$.

### Moderate objections resolved
3. **Mixed named syntax and de Bruijn indices in Section 4.2.** Draft 1 defined `Reads` via de Bruijn index arithmetic inside an otherwise named-variable presentation. *Fix:* Definition 14 and Lemma 15 now work purely in named syntax via substitutive 4-ary meta-operations $g$ and $\Six(i,X,m,g)$, with capture-avoiding variable choices written out in `Six.wrap` and `Six.run` (retaining Lean's `Reads`/`Six` only as a parenthetical crosswalk note).
4. **Missing freshness side-condition in `Series`.** Draft 1 omitted $k,t$ distinct and $k,t\notin\mathrm{FV}(b_j)$ from `Series`, which is needed to $\alpha$-rename $k,t$ away from growing contexts $\Gamma$. *Fix:* Added explicitly in eq. (14), Lemma 16(2), the `Series` definition, and Theorem 17(1).
5. **Unproved citation to `Repair.generation` in the proof for $Z$.** Draft 1 appealed to Lean's `Repair.generation` to invert $\emptyset\R \lambda d\ty X.\,u\ty T$. *Fix:* Theorem 17(2) is strengthened to relaxed-tree exclusion $\neg(\emptyset\Tjudg{n} m\ty T)$, and the proof of Theorem 2 for $Z$ in Section 5 now relaxes via Lemma 12 and inverts `(tr-abs)` directly on paper.
6. **Understated reliance on Python for the existence of $Z_{\mathrm{nf}}$.** Draft 1 framed `measure.py` as supplying only node/step counts. *Fix:* Section 5 explicitly states that both the existence/normality of $Z_{\mathrm{nf}}$ and its contraction count rest on the external Python computation, and states $\emptyset\D Z_{\mathrm{nf}}\ty M$ conditionally on that computation.

### Minor objections resolved
7. Corrected $\equiv$ to the reflexive--symmetric--transitive closure of $\one$ (Section 1).
8. Cleaned Definition 1 so eq. (1) states the existential branch directly without an inline `Final` turnstile, displaying `(final-exp)` separately below.
9. Added explicit family convertibility $A\equiv B$, explicit family definition for $A\rarrow B$, citation to Barendregt for standard $\D$ metatheorems, explicit ambient $\D$-valid context ($\Theta$ after the visual polish pass), family conversion in Lemma 5(1), and the sorting premise via substitution in Lemma 5(2).
10. Reconciled single-term and componentwise $\sigma$ in eq. (8) and added explicit freshness of bound variables in eq. (9).
11. Distinguished the inner product premise $d\ty C^\top\D \Pi l\ty H^\top.\,Y\ty\st$ from the outer premise $\emptyset\D M\ty\st$ in Proposition 8.
12. Scoped Definition 11 and Lemma 12 explicitly to $\lambda\st$, spelled out context-lookup preservation and binder $\alpha$-renaming in `Tree.move`, and justified freshness for $m,T$ in `(wk)`.
13. Removed stray de Bruijn "shifting $X$" phrasing in Lemma 13(1) in favor of the named lifting $\sigma' = \sigma[x\mapsto x]$.
14. Added $\tau_0,\tau_1$ to the list of closed terms justifying substitutivity of `Left` and `Right`.
15. Tracked $\mathrm{FV}(u_j)=\{l\}$ and $\mathrm{FV}(w_j)=\{d\}$ inductively in Lemma 16(1) to justify freshness in `Six.wrap`.
16. Replaced bare internal repository IDs (`#141`, `C001`, `C017`, `C018`, `C048`) in prose with descriptive text (keeping `E001` only in Section 7's reproduction note).

### Clean-room re-verification
The same clean-room reader re-read Draft 2 in full (still strictly without accessing any Lean, note, or experiment file) and confirmed that **all 16 objections were resolved with zero remaining mathematical objections and zero newly introduced logical gaps**.

## Separate statement-by-statement comparison with Lean and experiments

A second independent read-only reviewer compared every statement, term constructor, line link, SHA-256 digest, syntactic size count, and bibliography entry against the pinned repository files at commit `3166447bbe873225a4952e55d773c448a53fa4cc` (`formal/FrontierResearch/Rules.lean`, `Delay.lean`, `Repair.lean`, `Subject.lean`, `Functions.lean`, `Erasure.lean`, `experiments/paired-return-independent/{syntax.py,positive.py,negative.md,replay.py}`, `experiments/paired-return-short/{probe.py,measure.py}`, `reviews/paired-return-audit.md`, `reviews/paired-return-simplification.md`, and `notes/paired-return-prior-work.md`).

- **AST identity:** Confirmed exact node-for-node de Bruijn correspondence between Section 2's named terms ($U_0, U_1, \tau_0, \tau_1, \sigma, \delta, (\cdot)^+, S, J, E, j_0, j_1, \Delta_0, \Delta_1, \Omega, F, L, B, R_0, N, C, C^\top, H, H^\top, \alpha, Y, M_0, M, Z$) and `syntax.py`, including literal binder annotations $J(p)_0$ in $j_1$ and $\Delta_0\,x$ in $\Delta_1$.
- **Draft 1 discrepancies (10 items) resolved in Draft 2:**
  1. Removed unverified $\emptyset\Rchk M_0\ty\st$ assertion and defined WSR explicitly (matching Lean's `R`-only `SeedProof.checked`).
  2. Aligned on-paper vs. Lean-certified scope consistently across abstract, Theorem 2, Remark 9, and Section 5.
  3. Corrected polarity wording for Adams's printed conjecture (`Printed` derives strictly fewer judgments than `Final`, so the printed conjecture is strictly stronger and easier to refute) and linked the two-sort $(o\ty o, (o,o,i))$ control to `Functions.lean#L201-L229` while citing `C001.md` accurately as the one-sort $\lambda\st$ separation.
  4. Corrected Table 3 row 2 to `Delay.P, Delay.star (and Paired.e := sort ())` linked to `Delay.lean#L22-L23` and `negative.md#L14-L14`.
  5. Fixed `positive.py` line links for `SeedProof.checked` and `typedSeed` to `#L345-L347` and `#L345-L349`.
  6. Extended `measure.py` line links to `#L63-L154` so `normal` (`L63-L73`) is included.
  7. Completed and regrouped Table 3 declarations (`Conv`, `Red.fromSort`, `Repair.Everywhere`, `Repair.exactSort`, `pairedUpsilon`, `bigO1`, `bigD1`, `progH`, `declH`, `seedT`, `compute6`, `counter`, `bare`, `short`, `Repair.generation`, and `historical (S : Type)`).
  8. Replaced "two independent Lean replays" with "two separate fresh Lean 4.33.1 stdin replays" noting their shared syntax, positive generator, and ten-module import chain.
  9. Trimmed trailing blank lines from `Subject.lean#L127-L142`, `negative.md#L456-L467`, and `measure.py#L63-L154`.
  10. Separated `\cite{pollack94}` from `Repair.drop`/`Repair.finish`, tightened BHS to "strong normalization of types of the diagonal closure", tightened `C048` to "both active and a product result", and cited Pollack's DTP as Definition 4.3 of Pollack (1992).
- **Re-verification on Draft 2:** Confirmed **PASS** — all 10 discrepancies resolved, all 53 `\GH`/`\Lean`/`\Exp` macros (48 distinct pinned URIs at `3166447`) verified against `git show 3166447:<path>`, and all 4 SHA-256 digests, all size/step/declaration counts, and all 18 bibliography entries verified with zero remaining discrepancies.

## Visual polish, PDF build, and hyperlink verification

After both reviews passed, a visual inspection of all 18 rendered A4 pages (`pdftoppm -png -r 150`) identified seven purely typographical/layout refinements, none altering any mathematical statement, proof step, hash, or Lean link:
- widened Figure 2 arrow spacing so edge labels never touch state boxes;
- moved Figure 3 diagonal `TR-ABS` labels clear of arrow shafts;
- fixed a duplicated parenthetical token at the bottom of Definition 14;
- kept the lead-in sentence immediately above Theorem 2 with `\needspace{13\baselineskip}`;
- set `SeedProof.checked` in Theorem 2(1) in upright monospace (`\textup{\texttt{...}}`);
- renamed the ambient context in Lemma 5 from $\Delta$ to $\Theta$ to avoid visual reuse with the Hurkens predicate $\Delta$;
- added `\addlinespace` between multi-line rows in Tables 1 and 3.

The polished pages were re-rendered and re-inspected visually (zero clipping, zero overlapping labels, zero overfull boxes, zero font or rerun warnings).

- **Build environment:** Tectonic 0.17.0, Python 3.12.5, `SOURCE_DATE_EPOCH=1797120000`, `RAYON_NUM_THREADS=1`.
- **Managed build:** `python3.12 paper/compile.py paired-return` exited 0 with zero `Overfull`, zero `Missing character`, and zero `Warning:` lines.
- **Standalone build:** `SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 paired-return.tex` in an empty temporary directory produced a PDF matching [output/pdf/paired-return.pdf](../output/pdf/paired-return.pdf) **byte-for-byte**.
- **PDF metadata & fonts:** 18 pages, A4 (`595.28 x 841.89 pts`), 206,391 bytes, PDF 1.5, 35 subsetted embedded Type 1C fonts (Latin Modern and AMS).
- **Artifact digests:**
  - `paper/paired-return.tex` SHA-256: `98be961120b3db2e330facf2ca01626f4d442b3dfac44e830e6aaaf719cec90a`
  - `output/pdf/paired-return.pdf` SHA-256: `883a14cbbea9bf46fe14fdaafe4c1a9e0c32b767eba241d860edceb8b7cedfcf`
- **Hyperlinks:** All 65 distinct URI annotations extracted from decompressed PDF streams passed: 48/48 pinned repository paths and line ranges exist in commit `3166447`, and 17/17 external bibliography URLs (12 DOIs and 5 primary source/PDF/repository URLs) returned HTTP 200 or 206.

## Repository checks and dedicated Lean replays

All dedicated counterexample replays and external size calculations run separately from general CI (`scripts/check.py`, `scripts/reproduce.py`) and were re-executed fresh on Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Python 3.12.5 on 16 December 2026 (unchanged Lean/experiment sources from `3166447` / `2f9a405`):

1. **Product counterexample replay** (`LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-independent/replay.py`): **PASS** (47.59 s wall).
   - Concatenated ten-module import SHA-256: `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f`.
   - Lean stdin payload: 1,402,841 bytes, SHA-256 `32a0b7a5d9f09bc9cad84d8b06f32b82e3f014c767b802b1d895a9d47bc4e820`.
   - Axiom reports (7/7): `negative`, `reduceTarget`, `SeedProof.checked`, `typedSeed`, `closedWitness`, `refutes`, and `historical` each depend solely on `[propext, Quot.sound]`.
2. **Two-lambda witness replay** (`LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-short/probe.py`): **PASS** (48.10 s wall).
   - Concatenated ten-module import SHA-256: `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f`.
   - Lean stdin payload: 1,424,032 bytes, SHA-256 `6b3176887933de219fe8144e097154f17df4779594e6ce74d61aa588c3543095`.
   - Axiom reports (3/3): `bareR`, `shortNegative`, and `shortResult` each depend solely on `[propext, Quot.sound]`.
3. **External size & normalization calculation** (`python3.12 -B experiments/paired-return-short/measure.py`): **PASS** (0.06 s wall).
   - Contractions: `[720, 2031, 109, 220, 2031, 0, 1762, 90]` (total 6,963).
   - Counts `(tree nodes, redex occurrences, distinct subterms)`: product `M` `(4382253, 10545, 341)`, two-lambda `Z` `(2377821, 5717, 322)`, external normal reduct `Z_nf` `(1664959, 0, 828)` (the unreviewed `§123 Q(C)` row is kept outside Theorem 2).
4. **General repository checks & clean-checkout PDF rebuild:** Executed on the final integrated `main` commit (`python3.12 -B scripts/check.py`, `python3.12 -B scripts/reproduce.py --output <outside-dir>`, clean-clone `python3.12 paper/compile.py paired-return` and standalone Tectonic comparison, plus GitHub Actions `Research checks`); exact commit SHA, receipt verdicts, and CI run link are recorded on [issue 139](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139) and [issue 145](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/145).

### Limits and remaining questions
- **CI separation:** General CI checks repository structure, unit tests, static LaTeX checks, and the bounded finite diagnostic `E001` (`UNKNOWN`, giving receipt status `INCONCLUSIVE` even when the gate passes). CI does not run the dedicated Lean replays (`replay.py` and `probe.py`).
- **External peer review & priority:** Both mathematical and Lean-comparison reviews here are internal project reviews; external peer review remains open, and no priority claim is made because of gated historical texts documented in [notes/paired-return-prior-work.md](../notes/paired-return-prior-work.md).
- **Remaining mathematical questions:** Finding a smaller/normal witness without carrying $M$ as its type, establishing $\emptyset\Rchk M_0\ty\st$ or a direct $\Rchk$ WSR witness without Pollack's Lemma 4.12, and checking whether the unreviewed extensions (`§123 Q(C)`, `§§125–127`, or round-6 failure) can be independently certified.
