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

## Follow-up on the x-headed abstraction

Base 62ad8ee4795a2345fdd0e75980b2e28e9e6ded3b.
Proof snapshot fac1222653951fcea3cc0340b874e3adbe3896a4.

- [OneHead](../formal/FrontierResearch/CompatibleSubstitutions/OneHead.lean)
  constructs the inputs and discharges k with an actual typed constant
  lifted past x. The explicit negative premise excludes every old
  assignment at T. Without that premise the reduction handles the easy
  case directly. The construction reuses C032's encode and decode.
- [FixedBody](../formal/FrontierResearch/CompatibleSubstitutions/FixedBody.lean)
  needs the raw instantiated body of U as V. An arbitrarily reduced
  assignment would not justify the principal-result argument. The rule
  forming the extracted arrow need not return e. Its exact input sorts
  survive instantiation and strengthening. Only the final k application
  returns e. The universal equivalence is for Ω, not pointwise in every P.
- [Strict control](../formal/FrontierResearch/CompatibleSubstitutions/OneHeadTest.lean)
  checks both the impossibility of the old codomain and an answer with
  the unchanged body. The proof of taggedRepair uses a plan for b:D
  with its parameter unmarked, not a plan for λd:e.x a. The latter
  would fail the head check.

At the proof snapshot, clean infrastructure PASS and E001 UNKNOWN
(aggregate INCONCLUSIVE). Python 3.12.5 and Lean 4.33.1. Scoped build
and fresh kernel replay PASS. Of 18 theorem reports, arrowSort and
binder need no axioms. calls, universal and fixedCriterion use propext,
Classical.choice and Quot.sound. The remaining 13 use propext and
Quot.sound. No shared audit or import files changed. Add OneHeadTest
as a further root on integration. Repository-wide formal gate pending.

```sh
python3 scripts/reproduce.py --output "$(mktemp -d -t c82one)/check"
cd formal
lake build FrontierResearch.CompatibleSubstitutions.OneHeadTest
lake env lean ../results/compatible-substitutions/OneHeadAudit.lean
lake env leanchecker --fresh FrontierResearch.CompatibleSubstitutions.OneHeadTest
```

Independent reading confirmed the equivalences and strict example.
The reader highlighted that k belongs to the prefix of the constructed
pair instance. Its body contains k, so the sorting context is exactly
Γ,k:K,x:U. Only the extracted arrow is sorted in Γ alone. The negative
premise belongs to Test and Unchanged, not fixed. The scope of a comes
from typing x a with a weakened from the prefix. No separate closedness
test or normality assumption is imposed on a.

## Nested parameter application

Base 74d63984dff2ac8327dbc22ec434982f42e6e83f.
Proof snapshot a369b74d59bcf143b0f4f60c917990ae7414d068. The main
branch advanced to f2265cf during this work. Its new domain modules
do not change these proof inputs. Integration remains serialized at #85.

A separate reader checked both stages. In [Nested](../formal/FrontierResearch/CompatibleSubstitutions/Nested.lean),
readEta requires a bound on every assignment to every reduct of a call.
topG uses the actual product declaration to supply it. The two occurrences
of the call may reduce differently. Only the second occurrence is used
for extraction. The first is checked too when constructing the exact tag.
Layer.strict is an assumption for general inputs. It follows from the
forbidden old assignment in the universal reduction. The proofs do
not require an R sort for the argument's assigned type.

In [NestedDescent](../formal/FrontierResearch/CompatibleSubstitutions/NestedDescent.lean)
and [Tower](../formal/FrontierResearch/CompatibleSubstitutions/Tower.lean),
the reader confirmed the length and two-way invariant for exact stacks.
For clarity, the additional path in Next points **from V to the tag**.
Only the backward implication for solvability follows through this
path. No bound on term size or normalization is used. create constructs
a new strict layer without using a solution of the old one. Its last
argument changes from an application to a lambda. Choosing the domain
by fresh weakening is essential for the instance equation. The two
examples in [NestedTest](../formal/FrontierResearch/CompatibleSubstitutions/NestedTest.lean)
have distinct old assignments and both end with a sorted exact tag.

At the proof snapshot clean infrastructure passed on Python 3.12.5.
E001 reproduced UNKNOWN, leaving the diagnostic aggregate INCONCLUSIVE.
Lean 4.33.1 built the scoped modules. Of 37 theorem reports, formG and
smaller have no axioms. Check.lower uses propext only. criterion,
descend, restricted and lastCriterion use propext, Classical.choice
and Quot.sound. The other 30 use propext and Quot.sound.

```sh
python3 scripts/reproduce.py --output "$(mktemp -d -t c82nested)/check"
cd formal
lake build FrontierResearch.CompatibleSubstitutions.Tower FrontierResearch.CompatibleSubstitutions.NestedTest
lake env lean ../results/compatible-substitutions/NestedAudit.lean
lake env leanchecker --fresh FrontierResearch.CompatibleSubstitutions.Tower
lake env leanchecker --fresh FrontierResearch.CompatibleSubstitutions.NestedTest
```

### Dependent extension

At ec1200f1727e2f66f70eb69e0a70a61e05bdd7d1 the positive result
[Dependent.sorted](../formal/FrontierResearch/CompatibleSubstitutions/Dependent.lean)
builds the product at the original V. The assigned type of w in the
source plan is the twice-weakened M. The plan for Y is in the new
context and need not be the old formation proof. align uses variable
inversion and de Bruijn substitution to derive conversion of the two
codomains from the old assignment J. A separate proof of that
conversion is not an input. The subject of the new lambda is unchanged
after the specified substitution. All three reports for inner, align
and sorted contain exactly propext and Quot.sound.

```sh
cd formal
lake build FrontierResearch.CompatibleSubstitutions.Dependent
lake env lean ../results/compatible-substitutions/DependentAudit.lean
lake env leanchecker --fresh FrontierResearch.CompatibleSubstitutions.Dependent
```

Independent reading confirmed the indices in fn and arg, including
the lift under y. The premises on D, w and Y are plans, while z w:J
and the checker typing are separate R inputs. Arbitrary derivations
cannot be substituted for the plans by this proof.

At 13a985c46e8654c7aafeb770693e1092cd05ef2b clean infrastructure
passed, E001 UNKNOWN, aggregate INCONCLUSIVE. Fresh kernel replay
passed separately for Tower, NestedTest and Dependent. All three
are needed for the shared import and audit handoff. The combined
repository formal gate is pending integration. This final check
record changes no proof input.
