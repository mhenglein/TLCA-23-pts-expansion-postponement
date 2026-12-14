# Finite screening of the Compatible conflict criterion

Date / session: 14 December 2026 / compatible-screening-20261214.
Related work: C085 and the released CloudPilot23 supplement, coordinated in
[issue #123](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/123)
and [the parent thread](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122#issuecomment-7700912724).
Base: `ea6ef3fa6c24fd7a97c5da94fd03d8e18a344ac5`.
Status: completed finite classification; historical EP remains open.

## Exact question and assumptions

For a finite specification, decide the signature predicates `Joint`,
`AtDomain`, `Twin`, `Separated` and `Compatible` exactly, expose their
witnesses and failed obligations, and identify the smallest two-sort tables
outside the supplement's sufficient conflict-exclusion class.

The definitions are read from
[SortPaths](../formal/FrontierResearch/SortPaths.lean) and
[CloudPilot23](../supplements/CloudPilot23.lean). The finite experiment ranges
over every subset of four possible axioms and eight possible product rules
on two distinct labels. No term, context, reduction-path or derivation bound
is imposed because those objects are not enumerated.

## Route and evidence

The pre-implementation route and path claim are recorded in issue #123.
The [implementation guide](../experiments/compatible-screening/README.md)
specifies every input, closure rule, certificate field, correctness
direction, termination bound and error interpretation.

The production fixed point carries finite constructor derivations.
An independent verifier checks derivations and closure. A second algorithm
intersects all closed models, and a third uses an independently derived
two-sort characterization. Independent readers checked the mathematical
definitions and the certificate's adversarial cases. See the
[review](../reviews/compatible-screening.md).

## Results

All **4,096** labelled two-sort specifications agreed across the methods.
The following partition is disjoint:

| Class | Count |
| --- | ---: |
| Functional | 729 |
| Nonfunctional and separated | 1,494 |
| Compatible and not separated | 231 |
| Outside Compatible | 1,642 |

Thus the released theorem excludes `Conflict` for 2,454 of these tables.
The 1,642 failures are **UNKNOWN** for Conflict and historical EP. The
[two-sort note](../experiments/compatible-screening/two-sort-classification.md)
proves the classification and derives the counts independently by finite
arithmetic. There are 2,080 classes modulo swapping the two labels: the
swap fixes `2² × 2⁴ = 64` tables, so Burnside's count is
`(4096 + 64) / 2 = 2080`.

A smallest table outside Compatible has axioms `0:0`, `1:0` and rules
`(0,0,0)`, `(0,0,1)`, `(0,1,0)`. The sole failed ordered rule pair asks for
the absent `(0,1,1)`. It already contains the self-typed one-sort subsystem.
The guide gives a direct five-entry lower bound; this is not just a bounded
failure to find a smaller example.

[Deterministic results and source hashes](../results/compatible-screening/summary.json)
include certificates for the two published examples, a necessary mixed
choice, a nontransitive relation and the smallest outside-class table.
Commands are in the guide and review. No random seeds are used.

## Limits and integration

This is a Python-checked finite signature result and an ordinary proof of
the two-sort characterization, not a new Lean formalization. No Lean
definitions or proofs were changed. The existing supplement's theorem is
used only in its stated direction. A successful screen excludes one of
C085's mechanisms; it does not prove EP. A failed screen is not evidence
that every R typing of a particular term fails.

The contribution uses only the paths claimed in issue #123. Shared imports,
audit inventories, registries, generated indexes, paper sources and active
proof paths remain with their existing owners. The maintainer can register
this standalone diagnostic after review; it is not silently added to E001
or promoted to an established new claim.

## Next question

Can the five-entry outside-class table realize C085's exact inhabited
product conflict, or does a more semantic recovery argument still exclude
it? The certificate identifies the missing syntactic repair to investigate.
