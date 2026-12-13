# Review of Active sorts and product results

13 December 2026 · [Issue 77](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/77) · [PDF](../output/pdf/active-results.pdf) · [Source](../paper/active-results.tex) · [Scope and proof](../research/claims/C048.md) · [Lean review](leaf.md)

## Reader before Lean

A fresh reader compared the original TLCA sheet, [Poll, pp. 90–91](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=2), this article and the [cited odd-walk paper](../output/pdf/odd-walk.pdf). They read no Lean, outlines or previous reviews. They reconstructed the historical expansion with the sorted requested type reducing to the old assignment. They recovered the counterexample to literal replacement from the five sorts. They found agreement and the product implications coherent, including the two contexts and paths of length zero.

Their main concern was why the former parity argument remains valid. An initial draft referred to the earlier lemmas too briefly. We now state the gap-child argument, the choice of the marked sort, the properties of clear terms needed by the cited comparison induction and the strict refinement. We explicitly state which interpretation the example refutes. On rereading, the reader reported no remaining material objection. They suggested clarifying termination in a finite table with a possibly infinite ambient set of sorts. The final wording counts the finitely many rule inputs and forbids revisiting a component. We also displayed the two bound equalities explicitly and clarified that the substitution into the abstract context is typed. The integrator checked these edits against [choice of the sort](../formal/FrontierResearch/RuleRoute.lean#L41-L80), [comparison](../formal/FrontierResearch/InertModel/Compare.lean) and [refinement](../formal/FrontierResearch/InertModel/Fixed.lean).

The separate Lean reader checked [725799a](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/725799a2a4eca2aa3446e05a37743de1e1f8dda9). The article relies on the comparison and substitution inductions in Appendices B and C of its first reference. The result is conditional. Neither a forbidden walk nor a failure of syntactic uniqueness refutes historical EP.

## Article checks

- Built the single source with Tectonic 0.17.0 using `python3.12 paper/compile.py active-results`, one thread, 120-second bound. In a separate empty directory containing only the TeX source, `SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 active-results.tex` produced the same bytes.
- Inspected the four rendered pages. Checked A4, 11pt Latin Modern, 3 cm margins, embedded fonts, numbered theorem and lemmas, bibliography, separate verification section, text extraction and absence of overfull boxes or missing references.
- All 12 distinct PDF destinations returned HTTP 200. Checked the ten repository locations, including the eight Lean line ranges, against 725799a. The thirteen older sources and PDFs are unchanged. Public main verification is recorded on [issue 77](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/77).

```text
02e92131160d2b104b8ef7eaa26af9d37b29558e0865fecff01d68331f34bb6f  paper/active-results.tex
0f905ce95bba748aba92c1cfdd677ab69f702b1ad7777a98fd1625482dfb4fa0  output/pdf/active-results.pdf
```
