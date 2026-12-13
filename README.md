# TLCA 23 · Expansion postponement in pure type systems

**Can every use of conversion be replaced by reductions and at most one final expansion, keeping the exact context, term and type?**

**The [printed replacement](https://tlca.di.unito.it/opltlca/problem23.pdf) fails. We have no verified general solution to [Pollack and Poll’s question](sources/README.md#which-way-does-the-arrow-go).** To change the type of m from B to A, the printed rule checks B : s and B ↠ A. This duplicates reduction. The [historical rule](research/problem.md) checks A : s and A ↠ B. Here ↠ means zero or more β reductions. Both premises m : B and A : s must use no expansion, including in contexts, products, abstractions and applications.

**[Substitution at a reduced type (four-page PDF)](output/pdf/result-family.pdf)** · [Editable LaTeX](paper/result-family.tex) · [Lean theorem](formal/FrontierResearch/FamilySubst.lean#L78-L102) · [Proof review](reviews/result-family.md) · [Paper review](reviews/result-family-paper.md)

**New result.** Suppose Γ,x:A ⊢R b:B, Γ ⊢R a:X and A is convertible to X. R allows only reductions of assigned types. We can type b[a/x] in R at a reduct of B[a/x] if, after any ordinary typed variable map, every finite list of ordinary arguments at A ends at a type with a lambda-free reduct. This includes the empty list. [Exact condition and proof](research/claims/C043.md) · [Limits](research/questions/Q041.md).

**What remains.** Without that condition, does any reduct of b[a/x] have any R type? [This test in one countable system](research/claims/C029.md) is equivalent to the full historical problem. Only the test relaxes the required judgment.

[One function argument](research/claims/C044.md) now tests a remaining case where odd walks cannot reach an active sort. The [Lean equivalence](formal/FrontierResearch/WrapTable.lean#L183-L199) leaves [that test](research/questions/Q042.md) open.

**Systems covered.** Historical postponement holds if every closed walk in the product rules has an even number of domain steps. [Parity theorem](output/pdf/signed-rules.pdf) · [Sharper rule test](output/pdf/component.pdf) · [Lean](formal/FrontierResearch/Component.lean#L41-L75) · [Remaining cases](docs/results.md).

**Prior work.** Pollack posed the conjecture. Poll treated normalizing systems. Barthe studied injective systems with a different abstraction premise. Gutiérrez and Ruiz related postponement to cut elimination. Villatoro’s continuation transformation assumes cut-free input. See [sources, exact hypotheses and page references](sources/README.md).

## Working papers

| Read the PDF | Editable source |
| --- | --- |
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

[Paper guide and reviews](paper/README.md) · [Two-variable Lean proof](formal/FrontierResearch/PairTest.lean) · [First ten publication checks](reviews/publication.md)

## Reproduce the checks

From the repository root with Python 3.12, Lean 4.33.1 and Tectonic 0.17.0, run

```sh
python3.12 scripts/check_formal.py
python3.12 paper/compile.py
python3.12 scripts/check.py
```

The [Lean check](formal/README.md) includes axiom audits and fresh kernel replay. The weak normalization corollary also uses [Villatoro’s external theorem](research/claims/C017.md). The [paper build](paper/compile.py) compiles all twelve sources in sequence. For just the latest paper use `python3.12 paper/compile.py result-family`.

## Further results

[Argument tests at a returned variable](research/claims/C042.md) · [One function argument](research/questions/Q040.md) · [Direct calls](research/claims/C040.md) · [Identity wrappers](research/questions/Q038.md)

[Results, limits and open tests](docs/results.md) · [Printed rule counterexample](research/claims/C001.md) · [Current state](STATE.md) · [Plan](research/PLAN.md) · [Research index](research/INDEX.md)
