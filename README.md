# TLCA 23 · Expansion postponement in pure type systems

**Can every use of conversion be replaced by reductions and at most one final expansion, keeping the exact context, term and type?**

**The [printed replacement](https://tlca.di.unito.it/opltlca/problem23.pdf) fails. We have no verified general solution to [Pollack and Poll’s question](sources/README.md#which-way-does-the-arrow-go).** To change the type of m from B to A, the printed rule checks B : s and B ↠ A. This duplicates reduction. The [historical rule](research/problem.md) checks A : s and A ↠ B. Here ↠ means zero or more β reductions. Both premises m : B and A : s must use no expansion, including in contexts, products, abstractions and applications.

**[Odd walks and expansion postponement (PDF)](output/pdf/odd-walk.pdf)** · [Standalone LaTeX](paper/odd-walk.tex) · [Lean theorem](formal/FrontierResearch/InertModel/Quiet.lean#L48-L53) · [Paper review](reviews/odd-walk-paper.md)

**New result.** Draw two arrows from a product rule’s result sort to its two inputs. Count a step to the domain as one and a step to the codomain as zero. A sort p is active if p:q is an axiom and a rule has second input q. **Historical postponement holds when no odd closed walk reaches an active sort.** This allows several sorts for one type. [Proof](research/claims/C045.md) · [Lean](formal/FrontierResearch/InertModel/Quiet.lean#L12-L53) · [Example requiring the last expansion](formal/FrontierResearch/InertModel/Example.lean#L56-L105) · [Review](reviews/inert-model.md)

**What remains.** In particular, the one-sort system with ★:★ and rule (★,★,★) has an active odd return. The [general substitution test](research/claims/C029.md) is still open. [Q043](research/questions/Q043.md) asks whether reaching an active sort can matter if it is never a product result.

**Prior work.** Pollack posed the conjecture. Poll treated normalizing systems. Barthe studied injective systems with a different abstraction premise. Gutiérrez and Ruiz related postponement to cut elimination. Villatoro’s continuation transformation assumes cut-free input. See [sources, exact hypotheses and page references](sources/README.md).

## Working papers

| Read the PDF | Editable source |
| --- | --- |
| [Odd walks and expansion postponement](output/pdf/odd-walk.pdf) | [LaTeX](paper/odd-walk.tex) |
| [Substitution at a reduced type](output/pdf/result-family.pdf) | [LaTeX](paper/result-family.tex) |
| [Where an odd return must go](output/pdf/component.pdf) | [LaTeX](paper/component.tex) |
| [Closed walks in the product rules](output/pdf/signed-rules.pdf) | [LaTeX](paper/signed-rules.tex) |
| [Alternating product rules](output/pdf/alternating-products.pdf) | [LaTeX](paper/alternating-products.tex) |
| [One unused binder](output/pdf/one-unused-binder.pdf) | [LaTeX](paper/one-unused-binder.tex) |
| [One application of two variables](output/pdf/two-variables.pdf) | [LaTeX](paper/two-variables.tex) |
| [Keeping the codomain under the binder](output/pdf/stored-codomain.pdf) | [LaTeX](paper/stored-codomain.tex) |
| [When one sort suffices](output/pdf/one-sort.pdf) | [LaTeX](paper/one-sort.tex) |
| [Passing one lambda to another](output/pdf/passing-a-lambda.pdf) | [LaTeX](paper/passing-a-lambda.tex) |
| [One open call tests cofinality](output/pdf/one-open-call.pdf) | [LaTeX](paper/one-open-call.tex) |
| [One test for expansion postponement](output/pdf/parallel-development.pdf) | [LaTeX](paper/parallel-development.tex) |
| [One codomain for two premises](output/pdf/one-codomain.pdf) | [LaTeX](paper/one-codomain.tex) |

[Paper guide and reviews](paper/README.md) · [Two-variable Lean proof](formal/FrontierResearch/PairTest.lean) · [Edition checks](reviews/editions.md)

## Reproduce the checks

From the repository root with Python 3.12, Lean 4.33.1 and Tectonic 0.17.0, run

```sh
python3.12 scripts/check_formal.py
python3.12 paper/compile.py
python3.12 scripts/check.py
```

The [Lean check](formal/README.md) includes axiom audits and fresh kernel replay. The weak normalization corollary also uses [Villatoro’s external theorem](research/claims/C017.md). The [paper build](paper/compile.py) compiles all thirteen standalone sources in sequence. For just the latest paper use `python3.12 paper/compile.py odd-walk`.

The [finite diagnostic](experiments/records/E001.md) reports UNKNOWN. In a full reproduction receipt this gives INCONCLUSIVE for experiments. The [fresh replay](reviews/replay-once.md#end-to-end-result) and its axiom check have a separate verdict.

## Further results

* [Substitution at a reduced type](output/pdf/result-family.pdf) gives a sufficient test on result types for substitution and change of declaration. [Lean](formal/FrontierResearch/FamilySubst.lean#L78-L102) · [Proof review](reviews/result-family.md) · [Paper review](reviews/result-family-paper.md)
* [Five-node assignment](research/claims/C047.md). Any historical failure would yield one normal assignment of minimum size in a finite extension. No such failure is known here. [Lean](formal/FrontierResearch/PairWitness/Failure.lean#L89-L104) · [Next visit test](research/questions/Q045.md)
* [Identity arguments](research/claims/C046.md). An infinite path would require repeated uses of supplied identities. [A typed loop](formal/FrontierResearch/WrappedCalls/Loop.lean) rules out the simpler argument that counts unused supplies too. [Remaining condition](research/questions/Q044.md)

[Argument tests at a returned variable](research/claims/C042.md) · [One function argument](research/questions/Q040.md) · [Direct calls](research/claims/C040.md) · [Identity wrappers](research/questions/Q038.md)

[Results, limits and open tests](docs/results.md) · [Printed rule counterexample](research/claims/C001.md) · [Current state](STATE.md) · [Plan](research/PLAN.md) · [Research index](research/INDEX.md)
