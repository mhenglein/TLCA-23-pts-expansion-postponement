# Review of the comparison at a closed predicate

14 December 2026 · [A133](../research/approaches/A133.md) · [C107](../research/claims/C107.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [PairData](../formal/FrontierResearch/PredicateBinderCompare.lean) takes R typing of the predicate at the exact arrow. The delayed operator is the one with an unrestricted path, the immediate operator the one with the weak-head path. The initial I is sorted, with an existential sort. There is no assumption on how a reduct of L would be sorted. The comparison does not imply that p r has a product reduct with an R sort without these premises.
* The typing of h p uses the unchanged closed predicate. The bounds for all reducts are necessary conditions on assignments. [Inverting](../formal/FrontierResearch/PredicateBinderIdentity.lean) the extra lambda restores its domain before using the identity on s. The final dummy binder can be eliminated using e:e. Removing the remaining variables uses the sorted precursor and path of the whole arrow, avoiding strengthening at an arbitrary unscoped term. The [two converses](../formal/FrontierResearch/PredicateBinderExact.lean) recover even the unchanged subject on these data.
* [C096](../formal/FrontierResearch/PredicateBinderDirect.lean) supplies the exact domain path by concatenating the distinguished step and the rest. The identity used to build I changes its input assignment and retains the entire return. The construction is independent of the local length bound. A given pair carries no minimum size.
* [Packing](../formal/FrontierResearch/PredicateBinderNormal.lean) uses the recast last domain of sort e. An arbitrary product of sort e need not suffice. [The head calculation](../formal/FrontierResearch/PredicateBinderFeed.lean) at the inner body uses indices below the telescope length for the supplied entries, the length for the operator and the single substitution beyond it. Scoping of Πy:A.E justifies restricting the substitution to Z. Empty Z still has the last binder y. [The delayed path](../formal/FrontierResearch/PredicateBinderBoundary.lean) may reduce the annotation and codomain after weak-head evaluation. Exact substitution uses X:e but permits U:t at any t.
* [Tests](../formal/FrontierResearch/PredicateBinderTests.lean) gives six positive equivalences and existence of a failed pair. The proof uses the Ω⁺ and ★ results separately. The [restrictions](../formal/FrontierResearch/PredicateBinderFinal.lean) use only the mixed rules and axiom. In the two shaped tests the restriction is on p alone. Elsewhere it applies to the original subject. The ordinary-to-R result is used in the normal target context. The normality of the assigned type and of the result of plugging are never required.

## Independent reading

An independent read-only review of the Lean sources found no proof gap. It checked the scope of both encodings, variable indices, the direction of tracking, NF and WN before plugging, and the unbounded nature of the internal data. A separate search for a literal simulation of general data with a normal predicate identified the limitation recorded in A133. Neither review claims the general comparison.

## Verification

Proof commit `9796432e4049816e200f23deca448854e6fae7a5`, formal tree `22a44e36336598bc59317f0ba543b42fc39d530b`. Single-worker Lean 4.33.1 umbrella build and `python3.12 scripts/check_formal.py` passed, with 4,440 audited declarations and fresh kernel replay of 714 local modules. Among 57 new theorem audits, 13 use no axioms, 35 use propext and Quot.sound, and nine also use Classical.choice. No additional axioms or proof holes.

Registry build and validation passed. All 38 infrastructure tests passed via `python3.12 scripts/check.py` with Python 3.12.4. The issue records reproduction of the committed tree separately.
