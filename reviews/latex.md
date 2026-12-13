# LaTeX publication checks

13 December 2026 · [Issue 55](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/55) · [Working papers](../paper/README.md) · [Proof coverage](../formal/README.md)

## Scope

The starting [ten ReportLab papers](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/e548ce76757cf7a1a6df013e1a3293b839e56dd3/paper) gave the layout, examples, references and order of the arguments. The [revised set](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/44854b41025e133f9d350313e007b4af9fdddc50) contains native LaTeX with editable equations, inline links and one shared style. The old scripts remain at the paths cited in prior reviews. They can no longer write over the published PDFs.

The literal displayed TLCA step duplicates reduction. The first paper and the paper on binary marks now distinguish Poll's Theorem 12 from the reversed display in Corollary 13. See [both printings](../sources/README.md#which-way-does-the-arrow-go). Poll's substitution argument is a separate issue. The proof from strong normalization of marked terms is in Lean. The implication from ordinary weak normalization uses the cited theorem of Francisco R. Villatoro. Neither this result nor the restriction on product rules in [C036](../research/claims/C036.md) covers the unrestricted historical question. The one-sort test remains open.

## Clean build

Run the following in a checkout of the paper revision. The example uses a fresh temporary directory. Keep Tectonic's package cache available.

```sh
set -eu
out=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-23-papers.XXXXXXXX")
git archive HEAD | tar -x -C "$out"
cd "$out"
mv output/pdf reference
nice -n 10 python3.12 paper/compile.py
for p in reference/*.pdf
do
  cmp "$p" "output/pdf/${p##*/}"
done
```

PASS with Python 3.12.5 and Tectonic 0.17.0. The [guide](../paper/README.md) gives the bundle digest. The [script](../paper/compile.py) fixes the date and limits the time and concurrency. All ten rebuilt PDFs matched the committed bytes at 2499f0a and again after review at 07625aa. At 44854b4 the only further paper change was the distinction on pages 3 and 4 of signed-rules. Rebuilt just that paper in another clean export and compared the other nine with their clean builds at 07625aa. All ten matched. The directory comparison also found the source-only Git attribute file in the reference directory. The command above compares the PDFs only.

## Page and link checks

- Inspected renders from Poppler for all 54 pages. Each paper keeps its original page count and page divisions. The body stayed between the running header and footer. All fonts were embedded and had Unicode maps. The TeX logs had no missing glyphs, overfull boxes or LaTeX warnings.
- Compared the text extracted by page against the earlier paper inputs. The check normalized whitespace, equivalent glyphs, primes and mathematical typography and accounted for the two Poll corrections. At 2499f0a it found no remaining difference. After review the remaining normalized changes cover just five pages, four in signed-rules and one in one-unused-binder. The other wording and spacing changes only move prose outside math mode or set the relation symbol in roman type. This is a transcription test. In particular it cannot decide whether a hypothesis is sufficient.
- Compared PDF link annotations by page to the earlier PDFs. All 263 distinct destinations survived across 280 rectangles. Checked the 238 distinct pinned line references at their proof revisions and four section anchors. The 109 unique URLs after removing fragments all returned HTTP 200 on 13 December. That verifies reachability on that date only.
- The dedicated publication changes no Lean file. Formal replay is covered by [the most recent proof change](cast-head.md). No formal rerun for typesetting. No research experiments were run.

## Independent readings

A fresh mathematical reader worked from the TLCA sheet and Poll before reading [the paper](../paper/signed-rules.tex), without access to the Lean proof or earlier reviews in that reading. They reconstructed the direction of the last step and the main interval argument. They also compared the Poll sentences in the two earlier papers. The one-sort counterexample they described is in [the first paper](../paper/one-codomain.tex). Appendix A of signed-rules uses the two-sort version.

1. The reader questioned the colour of an arrow target on page 3. The target of an arrow from a blue gap has to be red **by closure and the colour change**. The first-change argument would put that target outside K, while every red gap is inside K. It is this contradiction that rules out acceptance. The proof does not assume that everything outside K is red. We retained the direction, expanded both contradictions and the reader accepted the explanation.
2. On pages 2–4 we wrote out preservation of both typing judgments, the choice of ending type, induction on the failed list, the scope of marks over all contexts and the comparison under substitution. Appendix C now shows why the lift and the substitution of an argument meet both hypotheses.
3. The reader then asked whether clarity of a sort requires subject reduction for all terms assigned that sort. It concerns only the available lists. A sort admits exactly the empty lists ending at a convertible type, independently of the argument class. For a gap the reduction test already holds against the smaller class, including its empty lists. This distinction is now explicit in [the definition](../paper/signed-rules.tex#L217-L222). Compare [Clear, leaf and lower](../formal/FrontierResearch/Barrier.lean#L59-L116).

A separate source and Lean reader checked the conjecture and final rule, sampled all ten papers at their pinned revisions and checked the local and unrestricted quantifiers on [the parity theorem](../formal/FrontierResearch/SignedRules.lean#L20-L73). They identified a typesetting defect on page 2 of one-unused-binder. We replaced it with the full sorting judgment and checked similar boundaries between prose and mathematics. The reader accepted the revised text, including the list induction, [interval refinement](../formal/FrontierResearch/Directed.lean#L41-L70), [comparison](../formal/FrontierResearch/ConflictList.lean) and [substitution](../formal/FrontierResearch/Spines.lean). These readings do not repeat every earlier proof review. The [guide](../paper/README.md) links the original reviews.

The mathematical reader withdrew both the sort and colour objections on rereading the revision. They requested one clarification of page 3. A “derivation over M” there always means **admission of this exact list of arguments with the given ending type**. If the failing list over M ∪ {y} did not use y, the same choices would admit it over M. That would force the test to pass. Thus the first missing triple in this list is precisely y. [List recurrence](../formal/FrontierResearch/Barrier.lean#L26-L54)

## Public verification

At [0816011](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0816011ac5d1532cbbdb17032029c10539645dce) on 13 December 2026, GitHub reported PUBLIC, default branch main, and the head matched the local checkout. All 20 relative README links to the [ten source and PDF pairs](../README.md#working-papers) were present. Unauthenticated reads at that revision matched the Git blobs byte for byte for the ten sources, ten PDFs, two READMEs, build command and local style. All ten PDFs match the clean builds above. Local infrastructure checks passed, including 35 tests. [GitHub research checks](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49118252336) passed. This is a publication check. It does not extend the scope of any theorem.
