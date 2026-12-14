# Following failed returns

14 December 2026 · [Issue 119](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/119) · [A110](../research/approaches/A110.md) · [C084](../research/claims/C084.md) · [Appendix D](../output/pdf/finite-plans.pdf) · [LaTeX](../paper/finite-plans.tex)

## Scope

Keep the [historical orientation](../sources/README.md#which-way-does-the-arrow-go) from [Rules.Final](../formal/FrontierResearch/Rules.lean#L90-L93). A failure concerns a particular required sort in a particular context. The top-level theorem does not require any change to the specification. It supplies necessary conditions for a counterexample. Neither [historical EP](../research/problem.md) nor [Q014](../research/questions/Q014.md) follows.

## Adversarial check of the proposal

An independent attack on the [proposal](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83#issuecomment-7690600321) correctly pointed out that [C083](../research/claims/C083.md) alone gives no R assignment at the chosen application. Miss has an existential body witness for the whole request. The failure of a syntax test does not produce the missing witness. [The dependent example](../formal/FrontierResearch/LocalBodiesControl.lean#L11-L29) has an R typing despite failing the test.

The fix is a separate [conditional inference proof](../formal/FrontierResearch/FailedReturn.lean#L43-L77) assuming successful return at every tested lambda body in the actual contexts. If inference fails at the root, negate this condition, extract a [literal occurrence](../formal/FrontierResearch/FailedReturnSite.lean#L12-L56) and unpack the [failed implication](../formal/FrontierResearch/FailedReturnSite.lean#L58-L100). No assumption of R assignments at arbitrary subterms enters this argument.

The reader also warned that convertibility of a trace endpoint T to the actual assignment C does not give a reduction C ↠ T, a typing at T or a shorter prefix. For [any reduct of T](../formal/FrontierResearch/FailedReturnSite.lean#L82-L85) use a further common reduct with C. The bound applies only to the [external part of the run](../formal/FrontierResearch/FailedReturnChain.lean#L14-L73). The [restart](../formal/FrontierResearch/FailedReturnChain.lean#L75-L79) uses the entire longer context.

## Controls and formal checks

* In the multivalued two-sort system f has a product whose codomain contracts to its variable. [Two traces](../formal/FrontierResearch/FailedReturnControl.lean#L10-L57) end at different terms. The argument is bound locally, the application fails the external-call test and the actual return property holds for all admissible data there. Thus no assignment at this occurrence can witness the proposed obstruction.
* [No normal form](../formal/FrontierResearch/FailedReturnControl.lean#L61-L68) uses an earlier [growing product](../formal/FrontierResearch/PairWitness/Controls.lean#L107-L111) for every natural index. It is R-sorted. This tests the no-normal-form predicate alone.
* Requiring the prescribed reduct to be C is an [admissible policy](../formal/FrontierResearch/FailedReturnPolicy.lean#L17-L26). No assumption is made about the computability of a policy. No example asserts an inhabitant of Failure or a demonstration of EP failure.

[Proof 33e168f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/33e168fa086c7e73ecae9d9fe122376c2604a0a5) · Formal tree `77b47c3108a3b3a452ef286b6d0646677bdd423e`. Combined build PASS. On a clean local clone with a copy of the Lake build cache, `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` passed on Lean 4.33.1. The exact audit covers 2,544 declarations. The fresh kernel replay covers 402 local modules. Of 31 new declarations, five use no axioms, six use propext and Quot.sound and 20 also use Classical.choice.

## Reading copy

[First reading copy](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/702e85d9d7beb6830f8fc826ae6deb1fafe92db7). The tracked PDF matched the build from a clean clone with `python3.12 paper/compile.py finite-plans` and the standalone Tectonic command at the top of the source. Inspected the two new pages. The first ten rendered identically to the preceding edition. All 35 previous targets remain. The 43 distinct URIs include 39 repository links checked against four pinned revisions, three DOI links returning 200 and a range request for the Adams sheet returning 206. Fonts are embedded and the link boxes are on the page.

## Paper-first reading

A fresh reader reconstructed [the first edition of Appendix D](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/702e85d9d7beb6830f8fc826ae6deb1fafe92db7/paper/finite-plans.tex) against the original, without opening Lean. The reader found no counterexample and asked for a proof of normal retyping, explicit inversion across weakening, clarification of the use of a plan and the zero-link case. [Revision 1bd248a](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/1bd248a087ac048f4706007cf22b3876fd03d6cb) adds Lemma 10 and the missing detail. The plan used for an external step does not itself have to meet M. The failed return already puts every descendant of the assignment in M. The plan supplies the reduction to a term using the shorter prefix.

The reader proposed requiring T ↠ C for **every** trace to justify the policy V = C. The quantifiers of [Admissible](../formal/FrontierResearch/FailedReturnPolicy.lean#L17-L26) require at least one allowed pair per input. [One trace](../formal/FrontierResearch/FailedReturnApplied.lean#L18-L41) reaches C directly. For other traces convertibility suffices. The stronger requirement would fail even for well-typed calls. In Example 4 apply the declaration of f without reducing its type. This gives C = (λy:e.y) d. The other trace ends at d and cannot expand to C by reduction. This last observation is the ordinary application rule and variable normality. The [formal control](../formal/FrontierResearch/FailedReturnControl.lean#L14-L57) checks the two traces, their inequality, the forward reduction and successful return.

Both clean builds again matched the revised PDF with SHA-256 `79291218a9ec66802bce5ab358e51894ca98edad96ff8151268e0d01ce4e756a`. Rechecked the ten unchanged page images, inspected pages 11 and 12 and verified all link targets.

## Independent Lean reading

The separate Lean reader inspected [33e168f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/33e168fa086c7e73ecae9d9fe122376c2604a0a5) and the six new modules against the judgment and sources. The reader confirmed that alternative starts at any persistent M member. In necessary, the initial member is chosen before the policy. An infinite path is then existential for that policy. A finite path permits a final segment of external calls, including zero. Link.progress implies strict context growth. Trace agreement only gives convertibility. The joint reduct starts the next link. It may differ from the prescribed endpoint.

The reader found no missing functionality, product availability or R subject reduction assumption. The controls show that a call outside the test can return, and a nonnormalizing term can have an R sort. Neither is a constructed member of M. The reader reported additional individual module checks with trust level zero. The integration evidence above uses the lead's combined build and separate fresh replay. No unresolved objection to the formal statement was reported.

On rereading the revised pages, the paper reader withdrew the trace objection and accepted the normal retyping argument subject to the uniqueness of the ordinary type up to conversion for variable spines. Lemma 10 supplies that induction explicitly, using uniqueness of lookup, product inversion by a common reduct and substitution of the same argument. Lean's [earlier normal retyping theorem](../formal/FrontierResearch/ExtraArgument/Fixed/Normal.lean#L87-L109) uses [sort uniqueness away from products and sorts](../formal/FrontierResearch/SortWitness.lean#L81-L96). No unresolved counterexample was identified.
