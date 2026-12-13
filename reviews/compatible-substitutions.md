# Shared-input proof review

13 December 2026 · [Issue 82](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/82) · [Statement and argument](../notes/compatible-substitutions.md)

Base 9e299dc2ea7dddd1788305d91e9b6bc01072d1aa.
Proof snapshot 423497e5a6ef9b9799569895db4252f08c9d0188.
TLCA-12 read only at 2d71038914d37ff7b856f82646428cce766392b6.
No imported theorem from TLCA-12. Its trace argument concerns words.
The interpretation on R substitutions is an ordinary argument.

## Objections and scope

A separate reader checked Replay and Controls. They confirmed the need
to check formation, the directed alignment in glue, and the distinction
between exact and inferred outputs. Their suggested ★ example against
convertible image assignments actually separates *exact* from inferred
assignments. Given any convertible assignment, confluence gives Infer
by reducing its type. Conversely Infer itself gives a convertible assignment.
The example is One.strictPair. The failed written-syntax approach and
the stronger exact replay falsified by C032 are recorded in the note.

In sevenFork the two local judgments are separately inhabited in one
target. The commonDomain lemma takes ordinary typings of the same term.
Soundness supplies those typings after product inversion and exactSort.
No common term exists even in another context. This checks the equality
constraint on images, without claiming any particular derivation forces it.
The example neither rules out C050's test nor resolves issue 80.

## Checks at the proof snapshot

From the root with Python 3.12.5 and Lean 4.33.1 run

```sh
python3 scripts/reproduce.py --output "$(mktemp -d -t compat82)/check"
cd formal
lake build FrontierResearch.CompatibleSubstitutions.Controls FrontierResearch.CompatibleSubstitutions.Exposure
lake env lean ../results/compatible-substitutions/Audit.lean
lake env leanchecker --fresh FrontierResearch.CompatibleSubstitutions.Controls
lake env leanchecker --fresh FrontierResearch.CompatibleSubstitutions.Exposure
```

Clean infrastructure PASS, 38 tests PASS. E001 UNKNOWN, aggregate
INCONCLUSIVE. Both Lean roots built and passed fresh kernel replay,
including Replay. Of 21 public theorem reports, One.step, One.base and
One.sorted use no axioms. headRen and original use propext. fiveLoss
uses propext, Quot.sound and Classical.choice via the existing five-sort
theorem. The other 15 use propext and Quot.sound. No placeholders.

Repository-wide formal audit NOT RUN. Integration PENDING. The shared
root import and audit inventory are outside this branch's scope. Before
the combined formal gate, the integrator must import both roots, update
the shared axiom audit and register any accepted claim. The existing
fresh-replay check expects all files under FrontierResearch to be reached.

A second reading covered Exposure and the ordinary equivalence. The
reader confirmed that exactPair keeps the sort and U context. They
requested a separate citation for the stronger per-answer equality.
The note now points to the public extract lemma. The reader also
confirmed the confluence correction above.
