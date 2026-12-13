# Review of one declaration and the two closed products

13 December 2026 · [Issue 87](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/87) · [C062](../research/claims/C062.md) · [Statement of the problem](../research/problem.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fe81ab464da37df82a19555c8b6d7208f587296a)

## Independent mathematical reading

A reader reconstructed C062 without opening Lean or the earlier reviews. The reconstruction used the fixed fork, the two new sorts, transport to earlier domains and the last rule at a. The reader found no counterexample and raised the following qualifications.

* The closed test has no sort-a premise. We invoke it on a specially constructed declaration F. The argument only needs to invert its R answer there.
* Reopening needs a finite, old, dependent context. Assertion 3 itself quantifies over all inputs. Only the reduction to that assertion constructs K from old syntax.
* Each codomain makes a single compatible contraction. The output for the weaker test may use an arbitrary number of reductions anywhere in the product.
* The sort required on K(U) is b. The recovered sort on U in Θ is q. The worked example has the prescribed common reduct, so it does not separate the two universal tests.

The claim and proof state these restrictions. One cannot remove all the original variables by weakening or drop a declaration on which another depends. The proof reopens the binders and reconstructs the original dependencies. The two fresh sorts change the specification used for the three-node test. No claim here shortens the context of [C060](../research/claims/C060.md) while retaining Θ.

## Independent Lean reading

A second reader checked [f594071](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f594071761e60da44080f51e01cfc8998d321e46) against the problem, the prior fixed-test result and the proof of [PairWitness.fixed](../formal/FrontierResearch/PairWitness/Calls.lean#L57-L65). They found no mismatch in the quantifiers or in binder recovery. Lean contexts store the newest declaration first. The reader traced bind and unbind to confirm the oldest declaration is restored first. They checked the identity substitution and the exclusion of fresh sorts on reduced old domains. They also checked that the final binder can only use Rule.strict to give result b.

An existential typing of the same subject need not have the particular type T. In these statements the return to **exact** historical EP uses [the reduction through the fixed fork](../formal/FrontierResearch/SingletonTest.lean#L123-L134) and the prior universal equivalence. One cannot simply take an arbitrary inferred type as a reduct of T. The [controls](../formal/FrontierResearch/SingletonControl.lean) were checked in both readings. The Lean theorem `Control.missing` asserts only R validity of the declaration and failure of R typing for the fixed subject. The argument ruling out its ordinary typing is given separately in C062. Neither reader found a counterexample to the equivalences. The source reader did not run a build.

## Verification

* Lean 4.33.1 checked all three new files in a single-worker run. In a separate test the lead restated the four criteria with the terms, premise judgments, two single-step paths and existential outputs written out. Each followed from the corresponding declaration with the same quantifiers. [Statements](../formal/FrontierResearch/SingletonTest.lean#L12-L28) · [Equivalences](../formal/FrontierResearch/SingletonTest.lean#L144-L162)
* The first aggregate run at [f594071](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f594071761e60da44080f51e01cfc8998d321e46) stopped because the inventory wrongly treated the filename Singleton as the namespace of OneEntry.embed. [fe81ab4](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fe81ab464da37df82a19555c8b6d7208f587296a) changed only the module field for the 23 entries to the shared FrontierResearch root. This keeps the namespace check and the import coverage check.
* The [inventory](../formal/audit.json) matches the exact axiom sets. Of the 23 additions, two use propext, 17 use propext and Quot.sound, and the four universal equivalences also use Classical.choice. No other axioms are admitted for these proofs.
* Ran `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` in a separate checkout of fe81ab4, reusing Lake build artifacts. PASS for all 1,858 exact reports and fresh kernel replay of all 295 modules. The clean reproduction, GitHub revision and public CI are recorded in [issue 87](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/87). The [bounded experiment](../experiments/records/E001.md) answers a different question.
