# When two products cannot agree

13 December 2026 · [Issue 52](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/52) · [Checked revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/66c5b93fd728f14fbd5df7a8bf6a4fac04972e48) · [C038](../research/claims/C038.md)

## Integrator readback

[Historical EP](../research/problem.md) uses at most one final expansion with a sorting for the new type and a path from it to the old type. The literal [TLCA display](https://tlca.di.unito.it/opltlca/problem23.pdf) sorts the old type and reduces it to the new. The failed candidate concerns the historical question. The separation theorem itself concerns untyped conversion for finite raw syntax. Its consequence for identity arguments already applies in D, with arbitrary ordinary conversions throughout.

- [Projection](../formal/FrontierResearch/WeakHead.lean#L115-L141) leaves at most one head step on the endpoint. At a product that step is impossible. [Head.factor](../formal/FrontierResearch/TwinStream.lean#L40-L48) repeats this argument without taking a further reduct of the endpoint.
- [Inside and Persists](../formal/FrontierResearch/TwinStream.lean#L51-L69) require at least one literal product, head steps only and one nonempty path on both sides. The endpoint can be in either order. No uniform bound on path length or on the products is required. Counting product nodes until the first nonproduct makes either projected component smaller. The induction only needs a common reduct of some pair in the relation.
- [noIdentity](../formal/FrontierResearch/TwinStream.lean#L139-L151) allows previous arguments but requires a variable head. It compares the domain weakened under the binder to the inner codomain without removing any variables. Ordinary product projection and uniqueness at a variable head give the contradiction. Neither global uniqueness of types nor normalization is used.
- The [two seeds](../formal/FrontierResearch/TwinTest.lean#L31-L42) are checked by the sound R certificate for an open template and two operators, followed by substitution. The template uses index 3 under three binders. The [head computations](../formal/FrontierResearch/TwinTest.lean#L44-L84) retain the two changed indices. Later stages have ordinary sort ★ by ordinary subject reduction and inversion. These arguments require no subject reduction theorem for R.

## Independent readings

The fresh mathematical reader reconstructed the comparison before inspecting code. The review accepted the descent, the refusal at arbitrary annotations, and both controls. It highlighted the printed orientation, the need for a literal product on one side and the lift on the domain. These conditions are explicit in the statement. The reader found no resolution of historical EP here.

The independent Lean reader checked the same revision against the sources, the controlled step relation, factorization, descent, variable-headed uniqueness, product inversion, the de Bruijn shifts, both controls and all 21 audit entries. The source review found no blocking defect. The tests only observe one binary product pattern at a time. No bounded inference procedure is claimed complete.

The reader initially called the printed orientation historical. I asked for a second reading and compared the rendered pages. [Poll, JFP p. 91](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf#page=3) checks B′ at a sort and writes B ↞ B′. His Problem 5 asks for a type below the requested type. Uniformly, [Theorem 2 and irreducibility of sorts](../research/problem.md) give the missing final premise. This differs from the literal display, as [Pollack’s table](../sources/README.md#which-way-does-the-arrow-go) also confirms. The second reading also brought out the reversed arrow in Poll's Corollary 13. See the [side-by-side comparison](../sources/README.md#which-way-does-the-arrow-go). No Lean statement uses Corollary 13 as a premise.

## Alternative attempts and corrections

One independent attack observed that if both sides can move, an identity redex can hide the difference between a type and its presentation. For example take ι = λA:★.A and use X ↦ (X → ι X) → ★ as the operator in [C018](../research/claims/C018.md). One can expose the product and erase ι on just one side. The types Tᵢ and ι Tᵢ are convertible. The checked [Z control](../formal/FrontierResearch/TwinTest.lean#L123-L151) is stronger for arbitrary reductions since its second presentation starts at a product. The two [negative tests for dropping hypotheses](../formal/FrontierResearch/TwinTest.lean#L177-L201) are independent.

Another attack suggested A(X) = (X → X) → X and the operator

    J(X) = Πk:((A(X) → X) → ★). k (λh:A(X). h (λz:X.z)).

This is well sorted for R-sorted X. The trace visits the outer lambda and can continue into the type X itself. The proposed inference from Deep(n,X) to this trace bound misreads [Deep](../formal/FrontierResearch/Descent.lean#L69-L87). Deep only bounds traces on instantiated codomains **after a product exposure**. For example X = ★ satisfies Deep(n,X) vacuously for all n but has a zero-cost trace. The same distinction invalidates rejecting an arbitrary application X solely because X itself has a finite trace.

For any R-sorted X, the result of h applied to its identity can still be X as written. The identity has the exact type X → X and no type conversion is needed in the call. A proof forcing an exposure of X itself is missing. Ordinary projections of a package headed by a variable likewise cannot expose a product. We draw no general impossibility conclusion about encodings.

## Verification

From a clean checkout at 66c5b93 use an unused output path outside the checkout.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output ../TLCA-23-replay-66c5b93
```

- PASS on 35 infrastructure tests, [789 exact axiom lists](../formal/audit.json) and fresh kernel replay for 114 modules with installed Lean 4.33.1 and Python 3.12.5. I compared the hashes of all 119 formal files excluding the guide with the receipt. Its formal, infrastructure and gate fields all say PASS. The aggregate infrastructure label describes the scope of mechanical verification.
- Of the 21 added audits, 3 use no axioms, one uses only propext and 17 use propext and Quot.sound. The latter include separation, identity refusal and identity acceptance.
- Experiments NOT RUN. There were no registered experiments. The two bounded certificate computations prove successful typings only.

The [next question](../research/questions/Q036.md) requires head evaluation to expose a body that must use its bound variable as a function. This would force the next product exposure.
