# Reading the two-variable paper without Lean

13 December 2026 · [C019](../research/claims/C019.md) · [Revised paper](../output/pdf/two-variables.pdf) · [Separate source and Lean review](pair.md)

A fresh reader used the [TLCA sheet](https://tlca.di.unito.it/opltlca/problem23.pdf), [Poll, article pp. 1–4](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=2) and [the first draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c0f0c3b6bc85ee535fc33035c4acdc1136e4ff89). They did not use the local notes or Lean. They reconstructed the printed and historical directions, the independent pair of variables, necessity by ordinary sorting of an application, the use of extra rules and the inversion forcing a sorted reduct. They accepted the worked example but considered the proof too compressed to sign off.

## Objections and response

- The converse for arbitrary P also needs extension tests. Page 1 now displays the two universal quantifiers and states the separate per-specification implication with the extra hypotheses. Page 2 makes the choice of Poll's orientation explicit. We do not presume the editor issued an erratum.
- The initial proof compressed substitution, generation and agreement. Appendix A proves them and separates the domain-only inversion needed for substitution from inversion under a binder.
- Page 3 names the original and inferred codomains. The second assignment need only be convertible to them. Appendix B traces both beta paths through the two introductions and application, then proves conservative reflection by induction.
- The reader questioned circularity in the final sort check. A decrease would be needed if that check were a recursive call during the induction. The induction instead proves the conclusion at a reduct for every ordinary proof, without invoking EP. Only after this lemma is proved do we apply it to two inputs of potentially unrelated sizes. Page 3 and Appendix B now distinguish the two arguments. The independent formal proof separates Repair.inferAll and Repair.finish.

Another independent reader checked [the proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af1236fb74d423248c18b26c4fcb44b7b1288f3d) and C019. They confirmed agreement via the declaration of the function and the force of the annotation after substitution. In particular the inner index 1 in the annotation refers first to y, then to the substituted variable. This review found no additional gap. The universal test is still open.

## Second reading

The original reader checked [cb4c85e](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/cb4c85e9fd99210f26b0a1eb207cab2112fcd6c8) without consulting Lean. They confirmed the quantifiers, the two separate applications of the uniform lemma and both appendices. They reported no remaining mathematical gap. They suggested putting the context lift before the two proofs on page 5. In the final text we gave domain inversion and lifting first, explicitly using ordinary weakening. The integrator rechecked this ordering and rendered the changed page. This last presentation edit was not separately sent to the reader.

## Checks

Rebuilt [8fed647](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8fed64765fafea65f4068fc4e437bffa98d1128e) from a clean Git archive with `python3 paper/pair.py` and the [paper tools](../paper/README.md). The four pages and two appendices reproduced byte for byte. SHA-256 is `b50dd9297ddf5f6ec75f773c6c933ce7eba6dd95d463d64d6a93c3362c9f7b9d`. Inspected all rendered pages. A draft subscript glyph was missing, so the revised notation spells out both indices. Checked the 26 distinct link annotations, their rectangles and named target lines at af1236f. All 11 distinct URLs without fragments returned HTTP 200. No proof code changed since the [clean Lean replay](pair.md).
