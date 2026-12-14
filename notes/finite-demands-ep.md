# Can finite demands on assignments prove historical EP?

14 December 2026 · [Global route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7716623452) · [Problem](../research/problem.md)

## Plan before investigation

Take any ordinary derivation in an arbitrary pure type specification. For each use of the assigned type record only the finite observations needed downstream. Try to prove by induction on the ordinary derivation that all finite demands have reduction-only responses. At application observe a product, join domains and pass the remaining demand to the instantiated codomain. At abstraction combine a demand for a sorted codomain with the continuation on that codomain. At conversion move demands across a common reduct. Remove the observations to obtain a reduction-only assignment below the requested type. Apply this also to ordinary correctness of types to supply the optional last expansion.

Try to refute the induction at the first nontrivial lambda. Can two individually satisfiable observations require incompatible choices? Can the next demand depend on an existential response? In particular, joining two sorted expressions by confluence does not imply that the join keeps either sort. No normalization or functionality may be assumed. Distinguish compactness of demands from realizability by finite derivations. Test up to eight variants, recording the obstruction if no global argument survives.

## Finite observations and their first three tests

Write H(m,T) in a fixed R-valid context when for each m ↠ m′ some m′ ↠ n and T ↠ U have n:U in R. Use ordinary typing for legal stacks of arguments and for the product conversions between calls, as in [C014](../research/claims/C014.md). A concrete success in H is a finite R derivation.

1. **Finite simultaneous requests on the same term do combine.** Join their requested reducts before using H once. For a finite list of convertible target assignments, one may reduce the resulting assignment further to a common reduct too. This uses only confluence and R reduction. It gives no H for the assignment chosen by this procedure. At λx:A.b, from R b:C and R B:q with B convertible to C, a join supplies an assignment of b but no q sorting of the join. H(B,q) would suffice by requesting a join with C. The change from one finite join to arbitrary requests is essential even in an induction on a finite proof, since C depends on a witness just constructed.

2. **Truncating calls.** Try K₀ = H, Kₙ₊₁(f) = H(f) and H(f a₁ … aₖ) for all finite legal stacks of Kₙ arguments after the permitted renamings. The defining operator reverses inclusion. Thus K₁ ⊆ K₀ and K₁ ⊆ K₂. Passing to the intersection or union as if these were nested is unjustified. Even and odd limits leave the two-sided gap of [C033](../research/claims/C033.md). The local finiteness of stacks is already used there. For the alternative truncation that consumes one level per application, deriving Kₙ(f a) uses Kₙ₊₁(f) and Kₙ(a). In a lambda test the newly supplied variable has only level n. In ★:★ put H₀ = ΠX:★.X → X. The legal body x H₀ x under x:H₀ asks the direct application induction for levels n+2 and n on the very same x. This refutes the budget accounting, without showing a strict separation of the predicates.

3. **Indexing requests by the number of beta steps.** Contracting a visible root spends a step. With no step left an application can be reassembled by joining its domain and the argument assignment. But to reassemble an *unapplied* lambda still needs a sorted codomain. A zero-step request on its subject does not bound the reduction of the codomain required at that premise. No bound by the length of the subject request follows from confluence. Even a single development can need arbitrarily large assignment delays [C007](../research/claims/C007.md).

## Can the negative tests be separated?

4. **Fresh test worlds.** Give an argument test the opposite parity at a fresh child world, following [C035](../research/claims/C035.md). Along the unfolding tree this consistently alternates classes L and U. But an application in a lambda body can pass the new variable back as an argument. Proving the application clause at the new world needs the old environment admissible there as well. For the body x H₀ x above, the head x must be available to test with the last x at opposite parity. Allowing both parities for *every* supplied x would require the reverse inclusion U ⊆ L on those inputs. The gap is not removed by renaming variables or duplicating worlds.

5. **Graded tests.** Give a legal triple a weight w in [0,1], require w = 0 on failure of H and try w(f a) ≥ w(f) g(w(a)) with g positive on positive inputs. In the abstraction case one needs the ratio w(b[a/x])/g(w(a)) bounded below uniformly over positive arguments, plus the empty test. Taking g(t) = tᵖ for p > 0 fails as an induction estimate. Already the estimate for the legal body x H₀ x with w(H₀) = 1 is only t·g(t) at w(x) = t. The quotient t has no positive uniform lower bound. This calculation applies to any such g. It does not bound what the body could achieve by a different argument.

There is a finite obstruction to proving positivity from the abstract test equations with additive error ε. Use one vertex f with a single failed application f f and a successful empty test. At g(t) = t the equation w(f) = min(1, ε/w(f)) has solution √ε for 0 < ε < 1. It tends to zero. No discontinuous division at zero is used. A bad interaction graph is not a PTS derivation. In particular the calculation gives no actual f at a self-applicable type with a failed interaction.

## Sixth test and decision

[The product-depth test](2026-12-14-product-depth.md) gives a concrete obstruction to any proof working uniformly with the listed local closure laws. Strengthening the endpoint test just on terms with unbounded product-domain paths leaves those clauses intact but rules out every fixed point. The actual test accepts the exhibited infinite example by a family of finite R proofs.

There is a useful elementary check on the fixed-argument question that motivated this search. In [C117](../research/claims/C117.md), suppose a has an R assignment V below A and no assignment answering A. A [C118](../research/claims/C118.md) walk from A to m preserves the refusal for **the same a**. It preserves the sort and gives Fits(A,m). Join m with V at U and reduce the assignment of a to U. Any answering assignment at m would answer A by transitivity. This observation gives no typing of m at a separately prescribed reduct.

I stop the finite-demand route here. The global question stays open. The positive feature to exploit next is that true handling accepts cofinal families with no depth bound. Can each ordinary proof generate a family of finite R replies that stays closed as a redex appears across a substitution boundary?
