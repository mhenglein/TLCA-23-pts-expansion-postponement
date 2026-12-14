# Review of several sort arguments

14 December 2026 · [C102](../research/claims/C102.md) · [A128](../research/approaches/A128.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [Bound and Row](../formal/FrontierResearch/SortInputs.lean) concern syntactic prefixes, with no normalization assumption on the tail. Whole additionally needs a generic tail with no product reduct. That property supplies a bound on inhabitants by ordinary generation, including for a convertible assignment. Only a shift is needed for the exceptional first call. Reduction of the weakened codomain preserves its independence by Thin.through.
* [End](../formal/FrontierResearch/SortInputsEnd.lean) can shorten a terminal to a literal sort. Product domains stay fixed in this relation. Its projection through arbitrary reductions allows domain reductions on both sides. Sorting is preserved by C031 at the sort endpoint, and otherwise by exact product inversion and reformation. At fireSort, the needed axiom comes from ordinary regularity. The R derivation of the operator alone need not provide an R-sorted assignment.
* [Output](../formal/FrontierResearch/SortInputsTyping.lean) shortens the assignment only. Before application the domain is reduced to the argument's shortened assignment. After application, the remaining comparison composes and projects through the translation law. Under a lambda the codomain comparison and product formation suffice. The translation does not require R subject reduction.
* [Ordinary comparison](../formal/FrontierResearch/SortInputsSpine.lean) tracks only conversion. At a first call the lambda bound comes from ordinary reduction of the whole substituted application. At each literal argument, the translated argument cannot be a lambda. The two [cofinality requests](../formal/FrontierResearch/SortInputsCofinal.lean) can use different domains. The cover is about raw terms. The R translation uses the second domain.
* C101 remains included. The [telescope](../formal/FrontierResearch/SortInputsNormal.lean) proofs use the mixed rules and normal retyping where required. C085 changes only in its normal-lambda case. The [fixed tests](../formal/FrontierResearch/SortInputsFixed.lean) leave every local variable intact. The C100 conditions concern the inner supply. Excluding permanent loss at all rounds need not establish R sort e at every round.
* An independent read-only reviewer found no gap in the two projections, cover or comparisons. The [strict example](../formal/FrontierResearch/SortInputsExample.lean) exposes a normal product. At the [boundary](../formal/FrontierResearch/SortInputsControl.lean), after a product is supplied as X, the next argument may be a lambda and may be returned unchanged. This defeats the decreasing bound.

## Verification

Proof commit `31d637397a9b71de38009254c1832f40149085ce`, formal tree `35fc7f8fc2968b8c24f6557ac6359f9776e0980c`. The umbrella build passed. Among 87 new audits, 23 use no axioms, six use propext, 52 use propext and Quot.sound, and six also use Classical.choice.

Lean 4.33.1 with one worker passed `python3.12 scripts/check_formal.py`, auditing 4,017 declarations and replaying 636 local modules in a fresh kernel. No proof holes or new axioms. The registry, generated index and 38 infrastructure tests passed. The clean reproduction receipt is summarized on the issue.
