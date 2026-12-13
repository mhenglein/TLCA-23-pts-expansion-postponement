# Review of the argument before substitution

13 December 2026 · [Issue 59](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/59) · [C042](../research/claims/C042.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/871041511d6adb447e4d27ebf22d485d3d5a27c6)

## Scope

The theorem gives a necessary condition for an upper triple outside the lower class. It applies to every specification, with no assertion of a gap. In a tight pair the classes agree at every type convertible to ΠX:t.X. The [question with extra binders](../research/questions/Q039.md) remains partly open. In particular, the proof needs additional hypotheses on those domains. The exact historical conclusion and final sort check are still in [the original problem](../research/problem.md).

## Direct tests

[FreshTest](../formal/FrontierResearch/FreshTest.lean) works in [λ₂](../sources/README.md#the-component-of-an-odd-return). It uses actual members of the upper class to make a second application possible after a type argument. The negative checks distinguish index zero under the first binder from the original free parameter now at index one. A typed substitution of a lambda changes the complete development of an application. A variable can lie in L despite a product domain. These examples check the restriction without assuming an unproved gap.

## Reproduction

From a clean checkout at `871041511d6adb447e4d27ebf22d485d3d5a27c6`, use a fresh directory.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/TLCA-23-fresh-spine"
```

Python 3.12.5 and Lean 4.33.1. Infrastructure, formal and gate returned PASS. The 35 tests passed. The kernel replay and all 875 audits in 126 modules passed. Of 27 new declarations, four have no axioms, 13 use propext and Quot.sound, and ten also use Classical.choice. The latter include both gap results and the agreement at a returned variable. All 131 formal file hashes apart from the explanatory README matched the checked revision. The outer result INFRASTRUCTURE_ONLY records that no research experiments ran. The separate formal step ran. The check uses the installed toolchain.

## Independent mathematical reading

The reader used the original question and earlier mathematical claims before any Lean or prior reviews. They singled out the step from a lambda argument to a product in the source domain. They checked ordinary subject reduction and generation at both heads, product inversion, the use of neutral images and the role of actual lower membership. They accepted the argument for arbitrary finite lists and the examples. An independent functional domain can still admit a lambda, so the argument does not give [Q040](../research/questions/Q040.md).

The reader first said the TLCA print confirmed the historical direction. I fetched and rendered the [one-page sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) again. It matched the [original digest](../sources/sha256.txt). On seeing the render the reader withdrew this statement. Both arrows point right. The lower rule checks the **old** B:s and B ↠ A. Thus a step in the printed two-rule system can simply be relabelled. For an ordinary D input the literal replacement still **fails** by [C001](../research/claims/C001.md). C042 addresses the tests for the other direction supported by [Pollack and Poll](../sources/README.md#which-way-does-the-arrow-go).

## Independent formal reading

A different reader checked 8710415 against the source question and the formal definitions. They confirmed the two implications for the tests, the exact de Bruijn bound, movement through fresh variables and conversions, and both instances of the theorem. The variable bound by the current product is excluded from its domain. The reader found no implicit normalization, injectivity or R subject reduction. They checked that the longer list witnesses actual upper membership. Its statement does not itself assert a typed substitution. The separate [typed substitution](../formal/FrontierResearch/ComponentTest.lean#L86-L94) does. No implication from the shape alone to a gap is valid.
