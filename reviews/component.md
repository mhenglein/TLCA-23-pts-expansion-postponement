# Locating an odd return

13 December 2026 · [Issue 57](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/57) · [C041](../research/claims/C041.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fe440a7e568888fec08ebea57d200e12b8ccbe9e)

## Scope

The result adds a necessary condition for a failing ordinary judgment to [C036](../research/claims/C036.md). Its contrapositive proves the exact [historical conclusion](../research/problem.md) on the stated class of specifications. The printed step is still covered separately by [C001](../research/claims/C001.md).

## Stress tests

In [the mixed system](../formal/FrontierResearch/ComponentTest.lean#L7-L65) an odd return can reach an active sort with no return path. The checked product uses both product rules and the final step is essential for a variable. This shows a strict improvement over the parity criterion. No assertion about prior normalization results follows.

An independent attack tried to remove all restrictions on substituting type arguments in a component without active sorts. It produced the [list calculation in Q039](../research/questions/Q039.md). A first argument becomes possible where previously none was. Its variable head cannot itself start a β step. This refutes the proposed reflection of lists. It supplies no failure of EP. [The shorter Lean example](../formal/FrontierResearch/ComponentTest.lean#L78-L94) checks the failure of rigidity itself.

## Reproduction

From a clean checkout at `fe440a7e568888fec08ebea57d200e12b8ccbe9e`, choose a fresh output directory.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/TLCA-23-component"
```

## Formal reading

The source and Lean reader confirmed the two rule directions, old interfaces, choice of mark, all four parities in the transfer to t, finite lifting and both R premises. The reader checked the shifted lookup, the actual argument substitution, the ordinary type conversion and the separate handling of codomains outside the component. No hidden R subject reduction or normalization hypothesis was identified. They requested a clearer distinction between the first available mark and the selected mark s. Section 1 now follows the choice to its last mark.

## Mathematical reading and disagreement

A separate reader reconstructed the argument from TLCA, Pollack, Poll, C041 and its predecessors without using Lean. This reader also consulted the earlier signed-paper review. The reader recovered the odd return, the missing argument path and the exact place where a type binder can prevent transfer. They requested explicit application generation, the original and target context conditions, the finite supporting table and transport of parity. The statement and proof now give those details.

The reader assigned the name λ2 to a different rule table and suggested that λ2 passes this test. This is incorrect. The [table following Kaiser, Fact 3.9.1](../sources/README.md#the-component-of-an-odd-return) uses (□,★,★) for polymorphism. With ★:□, this gives condition 2 at ★. [The checked specification](../formal/FrontierResearch/ComponentTest.lean#L73-L94) uses these exact entries. Our proof does not use the disputed labels. Separately the mixed example derives w:W in the single context y:a,w:y. There is no context change in a final expansion.

## Clean result

Python 3.12.5 with Lean 4.33.1 returned PASS for infrastructure, formal and gate. The 35 tests passed. All 848 names had exactly their declared axiom dependencies, followed by kernel replay for 122 modules. Of the 24 new entries, 11 have no axioms, three use propext and Quot.sound and ten use those two plus Classical.choice. The latter include the general component theorem, which uses the tight pair argument. The 127 formal file hashes excluding the explanatory README agree with the checked revision. The outer status INFRASTRUCTURE_ONLY means no research experiment was selected. The separate formal step ran and passed.
