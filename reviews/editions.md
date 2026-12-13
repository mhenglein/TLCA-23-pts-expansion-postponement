# Comparison of the twelve standalone editions

13 December 2026 · [Issue 71](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/71) · [Prior sources and PDFs](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/709d0ebafd00a586b90e6f0bba708c5a404ef2a6/paper) · [Compared editions](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ad9a6a896be2a8b57e1487d87ae9ea8eaf34cc0e/paper)

## Content

All twelve titles, PDF paths and author credits are unchanged. Each article now has an abstract, numbered results, proofs, a separate Lean section and references. Body text, examples, proof appendices, qualifications and revision-specific citations remain in the editable documents. Page directions within each paper now refer to sections. Locators in linked, pinned editions still refer to those editions. The component paper also points to [the later result](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/05d4eb44784d489268a6fe305734ee756eb157eb/research/claims/C045.md), which answers the question in its earlier source list.

I compared each original source with its replacement. I matched 468 original paragraphs, 3,324 formula fragments and 316 explicit link commands after accounting for spacing, display environments, list numbers, reference directions, headings and punctuation. These are containment checks on the original passages. They do not certify mathematical equivalence. I separately checked the statement boundaries, the scope of the examples and the preserved limits. In particular the marked-calculus corollary still uses an external theorem, the one-sort equivalences concern two specified classes, and the parallel lower bound counts rounds on the assignment after developing the subject.

## PDF checks

I used pypdf to compare the sets of URI targets for each old and new PDF. All 313 original targets counted separately per paper survived. The new files contain 347 targets on that basis, including 290 repository file links. I checked pinned Git objects, line ranges and section anchors. I checked the external destinations and the page or line numbers of the links with fragments. The repository revisions are ancestors of public main. I checked the A4 media boxes, title and author metadata, embedded fonts, annotation rectangles and text extraction. I rendered all 66 pages with pdftoppm and inspected the page layouts, then adjusted proof headings, references and breaks and checked the affected pages again.

| Article | Pages | Prior targets | Current targets |
| --- | ---: | ---: | ---: |
| [alternating-products](../output/pdf/alternating-products.pdf) | 6 | 32 | 35 |
| [component](../output/pdf/component.pdf) | 5 | 20 | 24 |
| [one-codomain](../output/pdf/one-codomain.pdf) | 4 | 11 | 14 |
| [one-open-call](../output/pdf/one-open-call.pdf) | 4 | 20 | 23 |
| [one-sort](../output/pdf/one-sort.pdf) | 5 | 26 | 28 |
| [one-unused-binder](../output/pdf/one-unused-binder.pdf) | 7 | 40 | 43 |
| [parallel-development](../output/pdf/parallel-development.pdf) | 4 | 19 | 22 |
| [passing-a-lambda](../output/pdf/passing-a-lambda.pdf) | 8 | 41 | 43 |
| [result-family](../output/pdf/result-family.pdf) | 5 | 17 | 20 |
| [signed-rules](../output/pdf/signed-rules.pdf) | 7 | 42 | 45 |
| [stored-codomain](../output/pdf/stored-codomain.pdf) | 5 | 19 | 21 |
| [two-variables](../output/pdf/two-variables.pdf) | 6 | 26 | 29 |

## Reproduction

I extracted only the twelve TeX files and the [builder](../paper/compile.py) at ad9a6a8 into an empty directory, alongside the [new article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/64f40dd99181279ae23a8d46bd2e78a94d6a06cf) at 64f40dd. The bounded sequential build with Python 3.12 and Tectonic 0.17.0 reproduced each PDF byte for byte. No local style file, separate bibliography or image was present. The log gate rejected warnings, missing characters and overfull boxes in development. The final build passed.

```sh
python3.12 paper/compile.py
git diff --exit-code -- output/pdf
```

These checks concern the new editions. The [article guide](../paper/README.md) links to the original mathematical reviews. Their page numbers describe earlier copies. The [public readback and handoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/71) cover integration. No proof input changed in this work.
