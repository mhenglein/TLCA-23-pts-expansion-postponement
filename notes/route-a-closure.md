# Route A. Testing both endings of historical EP

[Issue 136](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Rules](../research/problem.md) · [Checker](../experiments/route-a-closure/checker.py) · [Audit](../experiments/route-a-closure/audit.py)

A search hit requires an ordinary derivation **and** exclusion of every reduction-only ending. The checker tests the second condition for one judgment in a batch of finite specifications. Each bit represents one table. The input code lists the axiom pairs then the product triples in lexicographic order, starting at bit zero. Terms use de Bruijn indices and the newest declaration comes first.

## Why the search can stop on some infinite graphs

For each well-scoped term in a valid R context, compute types whose sets of reducts cover its R assignments. Every type returned needs its own R typing. A missing assignment is conclusive only if the corresponding table has no outstanding uncertainty.

* A variable starts at its weakened declaration and a sort at every permitted axiom result. A product uses all available pairs of input sorts and all licensed output sorts. At a literal sort it suffices to expose that sort by head reduction. Context validity is checked separately, one entry at a time.
* For application, expose a product in each function type by head reduction. Any reachable product is below this first one. Indeed, until the head redex contracts, the other steps lie inside its components or the remaining arguments. Contracting it first reproduces those steps by compatibility and substitution, including copies of the actual argument. It must contract on any path to a product. Repeat along the computed finite head sequence. A rigid non-product head cannot expose a product.
* For a product Πx:A.B, if one argument type joins A, reduce just the domain to their common reduct. This gives the result B[a/x]. Conversely, any application proof uses a reduct of the product, so the domain joins that argument type and the result is below B[a/x]. The comparison recursively checks components at rigid heads. Distinct rigid heads cannot join. Exhausted head or depth budgets yield uncertainty.
* For a lambda, traverse the reducts of every body type. At C, check **all** possible formations of Πx:A.C. A successful formation covers every further reduct on that path by type reduction alone. If none works, keep traversing. Memoization at C is per table. Every actual introduction uses such a body type, and subsequent type reduction may also change the domain. This argument uses inversion of the R rules, including weakening. Weakening lifts the premises and commutes with substitution.
* The exact ending asks whether a generator reaches the requested type. The expansion ending asks for an R sort of the requested type and a join with a generator. A literal target sort cannot reduce. A cycle in a recursive typing request, an unfinished reduction graph or a resource cap never licenses rejection. Positive witnesses can still succeed.

## First falsifiers

Run `python3.12 -B experiments/route-a-closure/audit.py`. The direct checker enumerates full finite assignment sets using the [older beta implementation](../experiments/pair-witness/probe.py). The pruned checker agreed on 12 queries in every labelled two-sort table (49,152 decisions) and on 54,138 complete assignment sets for terms of up to seven nodes in the valid sampled contexts. Raw tests checked 7,734 terms, 3,288 product endpoints and 48,205 pairs. These are bounded regression tests.

A greedy algorithm fails already with axioms 0:0 and 0:1 and rules (0,0,1) and (1,1,1). Put A = Πx:0.0 and C = (λx:0.0) 0. In k:C consider λd:A.k. The only sort of A is 1 and the only sort of C is 0. The product at C is unavailable. Reducing k's type to 0 allows the second rule, since 0 also has sort 1. The test returns UNKNOWN at a one-node cap and finds the typing at two nodes. A raw untypable self-application and a loop with an exit check two other sources of false positives.

This is an exploration script. It does not establish either answer to historical EP.
