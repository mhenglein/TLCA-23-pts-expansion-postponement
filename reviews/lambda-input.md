# A normal lambda input or a type without a normal form

14 December 2026 · [Issue 120](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/120) · [A111](../research/approaches/A111.md) · [C085](../research/claims/C085.md) · [Appendix E](../output/pdf/finite-plans.pdf) · [Source](../paper/finite-plans.tex)

## Scope

Keep [historical EP](../research/problem.md) in the same specification. [The Lean target](../formal/FrontierResearch/Rules.lean#L90-L93) requires reduction-only proofs for both premises of a possible final expansion. The printed arrow and sort premise are different. The exact failure criterion gives neither an instance of failure nor a general proof of EP.

## Two adversarial checks

One reader tested a spine of normal arguments. A single application can be handled by pulling a normal form back through the argument substitution. A product supplied by a normal argument can be used by inversion. But an R-sorted instance might merely reduce to the product we want. The reader objected that R has no subject reduction available there. This rules out just iterating a single R sorting.

The [proof](../formal/FrontierResearch/LambdaInput.lean#L12-L37) instead maintains the existence of a further sorting after **each** reduction. Lift reductions through a normal non-lambda argument using [StationaryArgument.pull](../formal/FrontierResearch/StationaryArgument.lean#L35-L74). Ask for the further product after the lifted reduction. Reduce the argument's assigned type to the new domain and use exact substitution. We need neither subject reduction for R nor a normal form of the original codomain.

A separate reader checked recovery of the required sort from cofinal sorting. A sort reduct is impossible and a normal reduct gives exact recovery. The reader identified [two different sorts for one product](../formal/FrontierResearch/InertModel/Example.lean#L62-L68) as a limit on an argument by uniqueness. [Conflict](../formal/FrontierResearch/LambdaInputCriterion.lean#L18-L23) retains the possibility. That example alone lacks absence of a normal form and persistent loss of the requested sort. No independence of the alternatives is asserted.

## Controls and formal checks

[Example 5](../formal/FrontierResearch/LambdaInputControl.lean) has actual R typings, a normal application, cofinal sorting at the product and an instance reducing to a normal form. Its identity contraction cannot lift through the substitution. The returned normal form has two R sorts. Thus neither a lambda input nor failure to lift demonstrates the obstruction. [A type without a normal form can have an R sort](../formal/FrontierResearch/FailedReturnControl.lean#L61-L69).

[Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c6e90246a0ee635ca37bed0cd72f2b755815d4bb) on formal tree `84b1fc90160e9f045019b0c54914e94b2646c77f`. In a clean single-branch clone with a local copy of the build cache, ran `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py`. Lean 4.33.1 passed the build, exact audit of 2,568 declarations and fresh kernel replay of all 406 local modules. The 24 new audited theorems split into five without axioms, six using propext and Quot.sound and thirteen also using Classical.choice. The standalone reproduction gate checks infrastructure separately.

## Reading copy

[First edition of Appendix E](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d41ee92d5c2a837fcd3ed5e79b45279018301072). Ran `python3.12 paper/compile.py finite-plans` in a clean checkout and the bounded standalone Tectonic command at the top of the source. Both PDFs matched the tracked file byte for byte. Inspected the three new pages. The first twelve rendered identically to the [prior edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/9e53a15fdec5b649d02bde37cee7415dff7826f4). All 43 previous targets remain. Of 51 distinct links, 47 pointed to source files or ranges at five pinned revisions. All three DOIs returned 200 and the Adams PDF range request returned 206. All fonts were embedded and all link rectangles on the page.

## Independent Lean reading

The source reviewer compared [the printed problem](https://tlca.di.unito.it/opltlca/opltlcasu30.html) and [Poll's Open Problem 5](https://kar.kent.ac.uk/21695/) with [Final](../formal/FrontierResearch/Rules.lean#L90-L93). They checked [extension past each bound](../formal/FrontierResearch/LambdaInput.lean#L41-L76), [site extraction including annotations](../formal/FrontierResearch/LambdaInputSite.lean#L55-L96), [the first loss](../formal/FrontierResearch/LambdaInputSite.lean#L28-L53) and [the branch split and converse](../formal/FrontierResearch/LambdaInputCriterion.lean#L67-L122). They found no coverage gap. The extra hypothesis in the last corollary is [uniqueness of the two kinds of output](../formal/FrontierResearch/Uniqueness.lean#L66-L69). The corollary makes no claim about all injective specifications. The reader did no compilation. The lead ran the separate replay above.

## Paper-first reading and repairs

A separate reader reconstructed the first edition from [the original question](https://tlca.di.unito.it/opltlca/opltlcasu30.html), [orientation notes](../research/problem.md) and the article before looking at any Lean. The reader raised six objections. [The revised article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0446f5846072b5b5f4b9a6d983951626ad510aca) now gives four pages for Appendix E.

1. The minimum is over inhabited blocked tuples. It does not require membership in M. The proof uses minimality once, at the head declaration. Later instances need not enter this class.
2. The induction proving the abstraction criterion supplies a tuple. Weakening and strengthening give the requested depth. Reducing C to its normal form keeps a tuple.
3. A visible local declaration is normal and sorted. For an older head y, a failure of cofinality below its declaration Y gives exactly the shorter tuple on page 16. Mere R sorting of Y does not suffice.
4. Lemma 12 states the comparison including the empty string and the substitution at application.
5. Lemma 14 separates support and transport. The product proof is supported before applying the typing induction at abstraction.
6. The application is a subterm of the chosen normal form. The returned N is a normal form of the actual instance of the chosen sorted product reduct.

The paper reader rechecked all six points and found no remaining fatal objection. The reader left the standard dependencies and use of the occurrence argument outside M for the source check. The lead verified [generation and product injectivity up to conversion](../formal/FrontierResearch/Uniqueness.lean#L21-L61), [substitution](../formal/FrontierResearch/Regular.lean) and [the new extraction](../formal/FrontierResearch/LambdaInputSite.lean#L74-L96). At extraction [data](../formal/FrontierResearch/LambdaInput.lean#L41-L49) supplies exactly ordinary sorting, R validity and the missing R sorting. No invocation of the earlier theorem requiring M is needed. The paper reader did not inspect Lean.

The revised 16-page PDF matched both clean builds. Compared all twelve earlier pages, inspected the four-page appendix and rechecked all 51 distinct links. SHA-256 of the [source](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0446f5846072b5b5f4b9a6d983951626ad510aca/paper/finite-plans.tex) is `8bdfad3327157126ca882ef7a5e3f5e508b028aeba08b38971892fdfc350b85a`. SHA-256 of the [PDF](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0446f5846072b5b5f4b9a6d983951626ad510aca/output/pdf/finite-plans.pdf) is `0fe67a9bdbcfa04c436ee781bebfa4dd95bb8995534d9226bbff7f3243638615`. The formal tree is unchanged. See [the integration record](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/120) for the combined revision, clean reproduction and publication checks.
