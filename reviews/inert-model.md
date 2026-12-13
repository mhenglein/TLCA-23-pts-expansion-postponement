# Review of the two-context argument

13 December 2026 · [Issue 65](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/65) · [C045](../research/claims/C045.md) · [Checked proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3734892844ecabf5d89436ffee7dbad6e2fcf193)

## Independent mathematical reconstruction

The reader started with the rendered TLCA sheet, then used the problem, Q034, the draft ordinary proof and its mathematical dependencies. They did not read Lean or earlier reviews. They distinguished the two arrows, reconstructed the two substitutions, the call condition, the comparison at opposite parities and the product repair. They verified both typings of H and that the requested expanded type in the example really is impossible in R.

They asked for four clarifications. Sections 5–7 now give the tightened pair inequalities, explain why a marked sort cannot be inert, spell out the fresh variable when the supplied value is a product or lambda and show both the codomain response and the final sort proof. They also asked how reduced context suffixes are handled. This route never transports an arbitrary derivation across a context reduction. Product handling changes the actual domain as it extends the environment. Final repair applies the identity instance in the original extended context. We retained the one-sort limit at the start of the argument. No unresolved mathematical objection was reported.

## Independent formal reading

A separate reader checked [0bd297b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0bd297b7fecbdbd5f627b96409137740d5490a5d) against the question and imported definitions. They checked the orientation, odd domain steps, even codomain steps, the variance of F and both refinement directions. They checked that world extensions permit arbitrary realizations and that the product subproofs survive the abstraction induction. They found no dependence on uniqueness of sorts, injectivity, normalization or finiteness of the ambient relations. Their acceptance depended on adding the missing example, import and audits and obtaining a clean replay.

The [example](../formal/FrontierResearch/InertModel/Example.lean) and [umbrella](../formal/FrontierResearch/InertModel.lean) were added after that formal reading. I checked them separately. The term h H uses H as a type argument and as the result. The strict control inverts application and variable lookup and rules out the expanded assignment by normality. Its conclusion includes ordinary typing, both R premises, the reduction, the exact final judgment and failure of direct R typing. The diagonal test proves only the graph obstruction. The one-function corollary uses preservation of quietness and [necessity](../formal/FrontierResearch/WrapSort.lean#L23-L28) for every tight pair. It does not need to preserve one old pair on extension. The equivalence in C044 and the partial Q040 result are unchanged.

## Scope and checks

All 106 added declarations were individually reported by Lean 4.33.1. Ten use no axioms, one uses Quot.sound alone, 72 use propext and Quot.sound, and 23 additionally use Classical.choice. The last group includes the model's fixed point, postponement and the argument corollary. See the [exact inventory](../formal/audit.json). The owner of [issue 66](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/66) integrated the three import trees and verified the generated declarations against a clean build. No proof that active odd returns are necessary and sufficient for failure is claimed.

The [combined clean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8cf631970ba56c0e2e335db39a6cb772526fa3a3) passed 38 infrastructure tests, 1,173 exact axiom comparisons and fresh kernel replay for all 180 local modules. The receipt matched all 486 tracked file hashes, including 185 formal inputs. Lean 4.33.1 and Python 3.12.5 ran with one Lean worker. The experiment manifest was empty at that revision, hence the separate INFRASTRUCTURE_ONLY summary. The formal and infrastructure gates both passed.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/results"
```
