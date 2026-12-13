# Review of the exact substitution test

13 December 2026 · [C013](../research/claims/C013.md) · [Proof revision ce97d0f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ce97d0fcf423bf45f247dcfc8b9449eb9b4fdecd)

## Independent review

A separate Codex reader inspected the pinned proof, the changes to Root and the common rules. They confirmed the two directions of the direct-call test and the restricted test Matched. The second use of the function hypothesis requests the actual annotation below the join with the argument type. The reader checked the application, substitution and domain paths, inversion of the two products, the flat EP conclusion and the genuine need for final expansion. They found no hidden normalization or uniqueness assumption and no contrary instance. They stressed that Disjoint is sufficient only. Control.exposed concerns commutation of development with substitution, not a counterexample to EP. No outstanding dissent.

## Integrator readback

Root.ofCombine leaves the stronger renaming induction intact. Only the rule for application now calls a parameter in the target context, after commuting renaming and instantiation. Applying the former application argument to this parameter recovers Root.follow and Root.sufficient with unchanged statements. Parallel.criterion still uses Root.sufficient. All downstream modules are included in the clean check.

The split uses an actual bound on the requested path and makes no unbounded decision about possible lambda reducts. matchBinder need not sort an arbitrary domain join. It asks for a lambda whose annotation has reduced to the join, then uses the sorted introduction premise of the lambda returned by the original hypothesis. In one branch exact R substitution suffices. In the other, the hypothesis is used only when d is syntactically a lambda and the full type L is available. The final type adjustment joins two reductions of E[d/x]. The branch cannot assume its raw demand is the endpoint of a typed subject reduction in R.

Disjoint concerns the **first and third** positions of rule triples. Erasure.chain used the second and third positions for a different obstruction. Neither hypothesis has been promoted to a necessary condition. In the flat example the only rule is (o,o,i). The new theorem gives historical EP and one explicit judgment has no R proof at its final target. The printed orientation cannot perform that expansion.

## Verification

PASS on a fresh checkout of ce97d0fcf423bf45f247dcfc8b9449eb9b4fdecd. Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output <fresh-directory>` on macOS arm64 with Python 3.12.5 and Lean 4.33.1. All 35 infrastructure tests passed, as did 102 exact axiom audits and kernel replay, including the revised Root module and all downstream modules. No registered search experiments. Of eleven additions, Functions.Control.exposed uses propext alone. The remaining ten use exactly propext and Quot.sound. This is a source check using the installed toolchain.
