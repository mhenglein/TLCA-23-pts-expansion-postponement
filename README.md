# TLCA 23 · Expansion postponement in pure type systems

**Can every use of conversion be replaced by reductions and at most one final expansion, keeping the exact context, term and type?**

**The [printed replacement](https://tlca.di.unito.it/opltlca/problem23.pdf) fails. We have no verified general solution to [Pollack and Poll’s question](sources/README.md#which-way-does-the-arrow-go).** To change the type of m from B to A, the printed rule checks B : s and B ↠ A. This duplicates reduction. The [historical rule](research/problem.md) checks A : s and A ↠ B. Here ↠ means zero or more β reductions. Both premises m : B and A : s must use no expansion, including in contexts, products, abstractions and applications.

**[Read the four-page working paper (PDF)](output/pdf/component.pdf)** · [Editable LaTeX](paper/component.tex) · [Lean theorem](formal/FrontierResearch/Component.lean#L41-L75) · [Proof review](reviews/component.md) · [Paper review](reviews/component-paper.md)

**What we proved.** For each product rule, draw arrows from the result sort to both inputs. If every closed walk takes an even number of domain arrows, historical postponement holds for arbitrary axioms. An odd walk alone cannot refute it. [Earlier paper and proof appendices](output/pdf/signed-rules.pdf) · [Lean](formal/FrontierResearch/SignedRules.lean#L20-L73) · [Review](reviews/signed-rules.md).

**A sharper test.** [A failure needs an odd return at a sort t with an axiom t:u](research/claims/C041.md). Either u is a codomain sort in some rule, or u is a domain sort in a rule whose result and codomain are mutually reachable with t. [Worked example](research/claims/C041.md#example) · [Why the proof stops](research/claims/C041.md#4-finish-and-limits).

[The two argument classes](research/claims/C042.md) agree at every type convertible to ΠX:t.X. If they disagree, following product codomains before substitution must reveal a domain that reduces to a product or a previous binder. [Lean](formal/FrontierResearch/FreshSpine.lean#L157-L178) · [Open case](research/questions/Q040.md).

[Substitution works without changing the term](research/claims/C043.md) if every result after any typed variable map and finite list of ordinary arguments has a lambda-free reduct. This includes types at sorts unable to reach an active sort. [Lean](formal/FrontierResearch/FamilySubst.lean#L78-L102) · [Open case](research/questions/Q041.md).

Separately, [direct calls cannot force infinite descent](research/claims/C040.md). An [identity around the called variable](research/questions/Q038.md) remains an open case.

**What remains.** [One substitution test](research/claims/C029.md) in a fixed countable system is equivalent to the whole historical problem. Suppose Γ,x:A ⊢R b:B and Γ ⊢R a:X, with A and X β-convertible. R allows only reductions of assigned types. Does b[a/x] have any reduct with any R type in Γ? Only the test relaxes the required judgment.

**Prior work.** Pollack posed the conjecture. Poll treated normalizing systems. Barthe studied injective systems with a different abstraction premise. Gutiérrez and Ruiz related postponement to cut elimination. Villatoro’s continuation transformation assumes cut-free input. See [sources, exact hypotheses and page references](sources/README.md).

## Working papers

| Read the PDF | Editable source |
| --- | --- |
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

The [Lean check](formal/README.md) includes axiom audits and fresh kernel replay. The weak normalization corollary also uses [Villatoro’s external theorem](research/claims/C017.md). The [paper build](paper/compile.py) compiles all eleven sources in sequence.

## Further results

[Results, limits and open tests](docs/results.md) · [Printed rule counterexample](research/claims/C001.md) · [Current state](STATE.md) · [Plan](research/PLAN.md) · [Research index](research/INDEX.md)
