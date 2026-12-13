# Verification of One test for expansion postponement

13 December 2026. [Paper](../output/pdf/parallel-development.pdf) · [Exact statement](../research/problem.md)

## Comparison with Lean

Theorem 1 uses the exact predicates in Parallel.Lambdas and Parallel.binderCriterion. The argument through lambdaPath, contract and liftStep is the argument on pages 2 and 3. The annotation W in the requested raw term need not be sortable. The binder recovered by lambda generation has type K below W. This allows the argument type to be reduced in the permitted direction.

The last paragraph of page 3 uses a shorter proof of the implication from arbitrary requests to EP. In a fixed context Parallel.follow with Parallel.count lets the proof follow a reduction of the sorted codomain. The inversion used here is Application.view for products. Keeping the domain unchanged gives Repair.Cofinal, hence Repair.sufficient. The Lean proof of Parallel.criterion instead passes through Root.sufficient and the application criterion. The shorter composition in the text is a mathematical derivation from these lemmas. It does not assume subject reduction for R.

Theorem 2 uses Delay.input, Delay.lower and Delay.upper. The text counts the single redex directly. Lean instead proves the lower bound on every endpoint by comparison with iterated complete developments. Both allow arbitrary further reductions of the subject.

## Reproduction

Both PDFs rebuilt byte for byte with ReportLab 4.4.9. All four new pages were rendered with Poppler and inspected. Of 19 distinct destinations, 16 are declaration lines verified at 609de5b. Two are the archived sources page and first paper at the same revision. The external TLCA sheet was fetched again and matched the original bytes. No formal sources changed in this issue.

## Independent readings

Two fresh Codex readers started with the printed TLCA sheet and then read the paper at da7df5e without Lean. Both recovered the two different arrows and the lower bound. The first reader objected that the bridge back to the original judgment was too compressed. An R judgment on a reduced subject in a new context cannot simply be pulled back. They also requested an explicit negative result for the literal rule and a distinction between parallel rounds and uses of the typing rule.

The second reader checked the two paths through the outer contraction. They asked for the full original lambda inversion, including the intermediate product and its sort premise. They also described A(n) as having n redexes. That count would make the lower-bound argument ambiguous. It has n application nodes, with just one visible redex when n is positive. Contracting it exposes the next.

Revision 170a6a6 adds a named lemma on page 3. It sets Δ = Γ, follows the codomain in that context and reconstructs the original judgment by induction on D. It explicitly gives the hypotheses of substitution and inversion, spells out the original product in the outer contraction, and gives the literal negative example on page 4. The bound now names parallel rounds and the text explains that one type-reduction inference can take an arbitrary finite path. The integrator rechecked the revised pages, the 19 destinations and the rebuild from an exported source tree. The revised PDF has SHA-256 `67c167529e9af127361e5bcf2da4ab93050f06ebab3aacd59c8c3cfb0c15b68f`.

The first reader returned to 170a6a6. They confirmed that the fixed-context lemma resolves the objection, verified the literal counterexample and confirmed that the type bound counts rounds. They regarded the argument as compact and dependent on the stated structural lemmas. Those are checked in Regular, Repair, Subject and Parallel. No unresolved dissent about either theorem. The universal lambda test remains open.
