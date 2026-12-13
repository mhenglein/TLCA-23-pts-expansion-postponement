# Review of changing a declaration without a product reduct

13 December 2026 · [Issue 43](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/43) · [Lean revision 63aaa39](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/63aaa398bf7e3a6ed91c2a0d74af617baad5127a) over bd319bc · [C031](../research/claims/C031.md)

## Integrator readback

NoPi excludes even a zero-step path to a product. It does not assert normalization. It holds for the application f z with variable head used in C011. The two statements in SortWitness have different inputs. Two sorts of a subject force equality or a reduction of the subject to a sort or a product. One assigned type avoiding both shapes ensures uniqueness up to conversion for every assignment to that subject. The [prior shape results](../sources/README.md#when-a-declaration-cannot-reduce-to-a-product) apply to ordinary typing.

The fixed endpoint Y lives in the new context. At a product both related types keep the same domain, and the endpoint shifts. At application only the argument assignment needs to join the domain. At formation, keeping the whole Y regardless of the desired sort would be unsound. The proof allows a further reduction to a literal sort when the two derivations produce that alternative. This adjustment is performed before lambda introduction. The context result keeps the subject. Its type need only reduce from the original assignment.

The second test in NeutralCase.criterion permits two successive R typings of an arbitrary reduct. It does not assume an R sorting of the original assignment. The first test retains the independent-repair and tree exclusions from C030. The result is a universal equivalence via Ω. Neither the application-only failure condition nor the product examples give a counterexample to EP.

## Independent review

The reviewer of 63aaa39 checked the original rules, imported definitions, assignments in both directions, shifted endpoint, lambda, product inversion, substitution, controls, audit scope and the two tests. They found no semantic gap. One compressed description of the failure case needs care. The argument itself is R-typed by assumption, and some reducts may also be. Untypability applies to all reducts of their R-assigned **types**.

A separate reader reconstructed C031 from the original rules without opening Lean. They checked the example and multiple possible sorts. They requested explicit product injectivity and substitution in the application case, recovery of the axiom in the literal case, exclusion of a lambda with sort assignment and precise shift conventions. Sections 1 to 3 now include these details. They stressed that the counterexamples concern the proposed extension of the relation only.

## Reproduction

The first fresh checkout of 63aaa39 stopped at a link to Q029 before running Lean. The accompanying note was still local. [f709aa7](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f709aa7ff27586602fac174097c78a5bc2ea31f3) removed the premature links. The formal tree is identical. Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` on that clean revision with isolated scratch and output directories. The 35 repository tests, 578 exact axiom audits and fresh kernel replay passed with Python 3.12.5, Lean 4.33.1 and macOS 15.7.9 arm64. The infrastructure and formal gates were checked separately. No experiments were registered.

Of the 31 additions, NeutralTest.inert and NeutralTest.sameDomain use no axioms. Another 27 use propext and Quot.sound. NeutralCase.combine and NeutralCase.criterion additionally use Classical.choice. The positive context change and substitution results have no such dependency.
