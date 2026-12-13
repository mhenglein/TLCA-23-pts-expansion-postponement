# Reading Alternating product rules

13 December 2026 · [Issue 47](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/47) · [Paper](../output/pdf/alternating-products.pdf) · [C033](../research/claims/C033.md) · [C034](../research/claims/C034.md)

## Scope

The theorem proves historical expansion postponement under a condition on product rules alone. The conclusion preserves the context, subject and assigned type, and checks the sort of the last target by reductions alone. The example also refutes the literal replacement on the [printed sheet](https://tlca.di.unito.it/opltlca/problem23.pdf). [Poll, p. 91](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf#page=3) gives the historical direction. The diagonal rule and arbitrary specifications remain open.

The independent [class and graph review](alternating.md) and [proof and definition review](tree-colour.md) concern the formal results. A separate reader used the original statement and paper without consulting Lean. These are internal checks. No external review or priority claim is implied.

## First reading

The reader confirmed the historical direction and the cyclic example. They withheld approval of the five-page draft. They wanted an explicit definition of the recursive comparison, the application case, the common reduct in a colour conflict, the absence of variables in a tree, and a fuller account of contexts and substitution. They also asked whether a separate tree alternative was needed.

[Revision 494e6af](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/494e6afe5b6f4dad04aca34ae4fbf6f34c0fe5f3/output/pdf/alternating-products.pdf) defines the universe of triples on page 2. Page 3 defines S by three clauses. The second clause already requires a tree reduct if the two sort colours differ. A separate alternative allowing an arbitrary pair of assignments at a tree would lose the information about assigned products used in the application case. The revised text projects both codomains and substitutes the actual argument. Page 4 applies ordinary subject reduction to both representatives at their join. For the list step it uses the sort carried by the representative, regardless of the initially chosen product sorting.

Appendix A states the test and safety predicates separately and proves the variable step. Appendix B tracks both components of a product through weakening. It checks the lifted substitution after reducing the binder type and then uses the precise path from the substituted codomain to the inferred body type. A nonempty list uses a different substitution, with its first argument as the image of the bound variable.

## Second reading

The same reader verified the six-page revision at 494e6af and found the proof reconstructible. They accepted the three clauses, the two uses of a common reduct, the syntax of trees, the change of context and both abstraction cases. They requested an explicit statement of product inversion and a named case for reduction of the assigned type. [The final text](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/2cbd1947cbf600785267831384f7589e70e79702/output/pdf/alternating-products.pdf) adds these two clarifications on pages 5 and 6. The integrator checked those lines against the reduction rules and substitution argument. There is no unresolved mathematical objection from these readings.

## Integrator readback

The paper mixes the two classes directly. The [Lean proof](../formal/FrontierResearch/RuleColour.lean#L46-L76) packages the list argument as exclusion of a single added triple and invokes the general colouring result. Both proofs use all lists and all permitted renamings. Page 4 uses [Spines.tested](../formal/FrontierResearch/Spines.lean#L350) on the reduction-only codomain typing and follows [Repair.inferAll and finish](../formal/FrontierResearch/Repair.lean#L30-L60). The formal theorem takes the same implication through [Spines.sufficient](../formal/FrontierResearch/Spines.lean#L358) and the previously verified application criterion. There is no step using subject reduction for R on the way to that conclusion.

## Reproduction

Rebuilt the paper from a new `git archive` export of 2cbd1947cbf600785267831384f7589e70e79702 after moving the committed PDF out of the way. Ran `python3 paper/alternating.py` with [the documented macOS fonts and ReportLab 4.4.9](../paper/README.md). A byte comparison passed. SHA-256 was `6c904a61d4717c63b568ed9670bc78be2fcb54e76afbaf8c8faf1da6570e0d75`. Inspected all six pages rendered with `pdftoppm`. The reported bottom margins were at least 95 points. All 33 link rectangles lie within the text area. Checked pinned source lines and section anchors against 45a9809, and all 15 distinct URLs before fragments returned HTTP 200 at 494e6af. The final patch left the links unchanged. No Lean files changed. The [clean replay and exact audits](tree-colour.md) for 45a9809 apply to the proof linked here.
