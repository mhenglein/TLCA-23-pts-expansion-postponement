# Finiteness for direct calls

13 December 2026 · [Issue 54](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/54) · [Checked proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/36e06ebc6293b5c523f39cd7facdf458c00b62c7) · [Ordinary proof](../research/claims/C040.md)

## Independent readings

The first reader reconstructed the argument from the original problem, C040 and the two questions without opening Lean or existing reviews. They recovered the finite record, the role of head determinism and the exact call under the inner binder. They found no counterexample and distinguished the looping identity from a call. Their description of the source combined the printed premises with the label “historical”. The [two readings are distinct](../sources/README.md#which-way-does-the-arrow-go). The printed rule sorts the old type and reduces it to the new one. The historical rule sorts the new type and reduces it to the old one. The proof under review uses neither expansion rule.

The formal reader independently checked the definitions and induction at 36e06eb. They confirmed the index shifts under nested binders, lookup in both parts of products and lambdas, transport by substitutions without a typing hypothesis, and endpoint uniqueness. They found no material objection. They requested an explicit explanation that [Next](../formal/FrontierResearch/DirectDemand.lean#L90-L98) is a relation on raw terms. C040 now makes this explicit. Only the starting term needs a typing. The formal result permits arbitrary choices at later stages.

## Attempt to extend to the identity

The first reader independently derived the one-step result for a wrapped call. In an ordinary typing, under h:X reduce ((λz:Y.z) h) a to h a. Ordinary subject reduction and variable generation force X to reach a product, even allowing Y to mention h. That is also the reasoning in [C039](../research/claims/C039.md#2-recovering-the-preceding-expression). A product at each individual stage gives no finite descent.

At neutral X, the substitution in [boundary](../formal/FrontierResearch/DemandTest.lean#L40-L59) is untyped. Both inputs are independently R-typed. The raw record survives their composition and fails after contraction under the binder. The wrapped output itself has no ordinary typing in the indicated context. The reader noted that for X = ★ → ★ the corresponding substitution **is** typed. In that case h ★ is typed too, so there is no contradiction. We must account for the type expected of the function supplied for u. See [Q038](../research/questions/Q038.md).

The direct theorem includes [a positive move](../formal/FrontierResearch/DemandTest.lean#L10-L19). In [the infinite control](../formal/FrontierResearch/DemandTest.lean#L97-L122) the initial term even has an R sort, and every next index shift is kept in the statement. The variable of the selected lambda has no argument, so these are not moves in Next. The control checks the need for the direct call. It makes no assertion of a β fixed point.

## Verification

At 36e06eb, using the installed Lean 4.33.1 and Python 3.12.5, choose an unused output path.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output ../TLCA-23-replay-36e06eb
```

The gate, infrastructure and formal fields all returned PASS. The 35 infrastructure tests, [824 exact axiom audits](../formal/audit.json) and fresh kernel replay across 119 modules passed. The 124 hashes of formal files other than the guide matched the receipt. Six of the 20 new audits report no axioms. The other 14 use propext and Quot.sound. These include the main theorem. Two existing private proofs in HeadFrame are now public and audited. The test for direct calls decides only the syntax of a finite term.

The aggregate label is INFRASTRUCTURE_ONLY. Experiments NOT RUN. No claim of exhaustive search, no use of strong normalization, and no decision of the unrestricted historical question.
