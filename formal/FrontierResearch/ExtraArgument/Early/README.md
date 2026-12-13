# A sorted result before the literal r visit

13 December 2026 · [Issue 80](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/80) · [Q017](../../../../research/questions/Q017.md) · based on [the paired stream](../Literal/README.md) at `ca8d31073bad541e0ec501d0bcf5b256dc23fd38`.

**Every stage passes the two-variable test.** The single infinite sequence from [issue 72](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/72) has reduction-only sort e throughout. For any sorted input convertible to the next domain, the call already has a sorted result before the body reduces to the literal r visit. Thus repeating these visits cannot by itself give a failure of historical expansion postponement (EP).

**The final argument alone gives an equivalent test for universal EP.** In one fixed countable system take the normal subject λd:r.x, where x is the newest variable. In every reduction-only valid context in which it has an ordinary type, must it have *any* reduction-only type? This question remains open. A smaller subject always passes. This counts the subject. [C047](../../../../research/claims/C047.md) counts the type assigned to a two-variable application.

Here D is ordinary typing, R permits only reduction of the assigned type, ↠ is compatible β reduction and ≡ is conversion. See [the two targets](../../../../research/problem.md). All results below except the final bounded checks are proved in Lean. No step uses subject reduction for R.

## Where to stop

Use the [three-sort table](../../PairWitness/Controls.lean) with e:e, r:r and rules (e,e,e), (e,e,q), (q,e,e), (r,q,e). Let Γ contain just the [declaration of k](../Literal/Handler.lean). For every natural i we have

    Wᵢ ↠ Vᵢ = Πy:Wᵢ₊₁. Bᵢ₊₁ y
       ↠ Lᵢ = Πy:Wᵢ₊₁. (k a(Vᵢ₊₁,y)) (λd:r.y)
    a(V,y) = λb:(ΠA:e.A → e). b (r → V) (λd:r.y).

For the second arrow, unfold Bᵢ₊₁ under y. It yields the fixed handler applied to Wᵢ₊₂ and Bᵢ₊₂. Two contractions expose its function on Vᵢ₊₁. One more supplies y. The first argument really uses y, even modulo conversion.

Suppose Γ ⊢R U:p for *any* sort p and U ≡ Wᵢ₊₁. For each F below ask if Γ,x:U,f:F gives f x an R assignment which itself has an R sort.

| F | Answer |
|---|---|
| Wᵢ | Yes, use Bᵢ₊₁ x at sort e. |
| Vᵢ | Yes, the same result works. |
| Lᵢ | Yes exactly if U ↠ X for some Γ ⊢R X:q. |

All three declarations have R sort e. Vᵢ also has R sort q. The last row therefore passes for U = Wᵢ₊₁ by taking X = Vᵢ₊₁. **No strict separation is claimed.** See [stream, compare, lateCriterion and lateSelf](Rigid.lean).

### Why the earlier result works

[changeArgument](Result.lean) applies in any specification. Suppose A and U are convertible with R sorts, possibly different. If Γ,y:A ⊢R F y:s with F from Γ, the same judgment holds with y:U. Invert application to get F:Πz:L.C. The declared type of y reduces to L, and C[y/z] reduces to s. Substituting this variable is just a renaming, even when indices coincide. Reflect the reduction through that renaming to get C ↠ s. Reduce the codomain first. Now drop the unused y from the typing of F and lower L by one position. Join that lowered domain with U. Reduce both assigned types to the join and apply. No sort of the join is needed.

Thus from Wᵢ ↠ Vᵢ we may join the domain with U to type f x, then use the lemma to sort its result. Two premises still need proofs for every i, namely Wᵢ:e and Bᵢ₊₁ y:e under y:Wᵢ₊₁.

### Why the evolving terms are R typed

Work in ★:★ with the handler a variable. Ordinary subject reduction and product inversion give D typings of every required stage and body. For R, the issue is reintroducing the lambdas around each updated pair. An argument may have a type convertible to the declared domain without having that exact type.

1. [Iterate](Iterate.lean) studies replacing f by λa:A.λb:B.f x y for a fixed pair of expressions x,y. Type this operation first with the constant body ★ in place of f's result. Inversion gives both argument typings at reduced domains, including the second domain after instantiating the first. The same reductions work for any result Z of f. Leave Z unchanged until substitution. The new result is Z with a,b simultaneously replaced by x,y.
2. To abstract again, this instantiated result must have an R sort. [Template](Template.lean) proves a sufficient syntactic test. External slots allow variables, terms with some R assignment and applications of these. Given an ordinary typing, uniqueness up to conversion in ★:★ lets us join argument types to domains. Products use the two checked sorts. For a lambda ending in h u v the test requires a locally declared two-input product for h. It checks both inputs and recursively checks the instantiated result. This last check supplies the sort for abstraction. The test is sufficient only.
3. [Frames](Frames.lean) checks both update operations. Iterating d,d′ only builds applications from closed parameters and variables. The iterated updates of p,b are themselves iterations of the first operation on variables. [Seeds](Seeds.lean) checks the initial types and the four result templates from the [paired definitions](../Literal/README.md).
4. [Stages](Stages.lean) puts these components together by ordinary uniqueness on each application. Embed ★ as e and substitute the [typed handler](../Literal/Handler.lean) exactly. This proves [allR and familyR](Result.lean), independently of the open EP question in ★:★.

### Why the later condition is exact

In Γ,x:U the term λd:r.x has an R assignment exactly when U has a q-sorted reduct. Invert abstraction and product formation. The only sort of r is r and every rule starting at r needs q on the right. The assigned type of x reduces from U weakened twice. Drop the two unused positions from this sorted reduct by strengthening. Conversely a q-sorted reduct gives the product for abstraction. This is [demand](Demand.lean).

For Lᵢ the [principal assignment theorem](../../PairWitness/Principal.lean) reduces the question to sorting some reduct of its body under x:U. Every such reduct retains the variable head and the final normal argument, so inversion forces the condition. Conversely join X and Vᵢ₊₁. Form the products r → X and r → Vᵢ₊₁ using their q sorts. Reduce their codomains to the join when applying the chooser. The projection a(Vᵢ₊₁,x) get reduces to r → Vᵢ₊₁, so the same join types the final application. This also proves the formation of Lᵢ itself.

## The fixed three-node question

For an old specification P with e:e and all (p,e,e), use [the extension](../../PairWitness/Lift.lean) by fresh q,r. Add just r:r and (e,e,q), (q,e,e), (r,q,e). Write □b for Πw:e.b with w fresh. The following test uses only old declarations, including the one for x.

    U = (λz:A.□b) a
    If Γ ⊢R U:e in P, does Γ,x:U ⊢R λd:r.x : T for some T in the extension?

[threeSort and universal](Demand.lean) give the exact scope.

* With P = ★:★ the extension is the three-sort system of this stream. The test is equivalent to EP for ★:★.
* With P = [Ω](../../../../research/claims/C024.md) the extension is one fixed countable system Θ. The test is equivalent to historical EP for every specification. Contexts and old terms are unbounded.

For the forward direction in either old system, ordinary subject reduction gives □(b[a/z]):e. EP restores R at this exact sort. Every rule returning e in the old system has second input e. Rebuild the box at q in the extension and apply `demand`.

For the converse take any R-typed direct call (λz:A.b) a. Use the [C047 construction](../../PairWitness/Calls.lean) with a fresh checker h. It gives both old typings at e

    I = h a ((λz:A.b) a)        U = (λz:A.□(h z b)) a.

Apply the test to U. By `demand` there is an R reduct at q. The root of U must fire since no application has terminal sort q. [forceBody](../../PairWitness/Fork.lean) recovers an R-typed reduct of h a (b[a/z]). Project back to P. The head h stays a variable, so application inversion recovers an R assignment of a reduct of b[a/z]. Drop h by strengthening. The [direct call equivalences](../../HeadCall.lean) finish the proof.

[Short](Short.lean) also gives two formulations in Θ. Either one suffices.

* **One normal subject.** For every R-valid context and every ordinary typing of λd:r.x, require some R assignment to this same term.
* **One root contraction.** In Γ,x:U, if (λz:V.λd:r.z) x has any R assignment, require some R assignment to λd:r.x. Here V is from Γ. No comparison of the two assigned types is required.

Universal EP gives the first by forgetting the final type comparison. Ordinary subject reduction gives the second from the first. For the converse use I,U above and V = □I. Then V:q and V ≡ U by one step from each side. Form the outer lambda at Πz:V.(r → V), then use the join to apply it to x in R. The root test supplies precisely the last argument needed by the preceding proof. This refines the [constant function test](../../../../research/claims/C025.md) for universal EP.

Counting every constructor, sort and variable, including annotations, λd:r.x has three nodes and is normal. [smaller](Short.lean) proves that in every R-valid context any ordinarily typed subject of size below three already has some R assignment, by lookup or an axiom. This is a conditional minimum for failures of this particular property. No failure is known.

## Reproduction and limits

From the repository root, run `python3.12 experiments/extra-argument/early/check.py`. The [runner](../../../../experiments/extra-argument/early/check.py) sets one Lean worker, builds the two roots with Lean 4.33.1, checks [statements, controls and axiom sets](../../../../experiments/extra-argument/early/Audit.lean), and runs leanchecker on all nine new modules. The universal equivalences use classical choice through the imported universal reduction. See [issue 80](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/80) for exact revisions and clean replay.

The [bounded probe](../../../../experiments/extra-argument/early/probe.py) uses the raw evaluator from issue 72 with opaque parameters. It checks ten stages with 64 steps per phase. A stale product, a missing shift, an e annotation and the wrong variable fail to match. A one-step budget gives UNKNOWN. [Saved output](../../../../results/extra-argument/early/probe.json) includes source hashes. These checks establish neither typing nor infinity. The Lean controls separately rule out a bare e in place of a suitable input and reject an unprotected head or unchecked codomain in the template test. Failure of that sufficient test leaves typability UNKNOWN.

**Next question.** For the old inputs U above, can one obtain a q-sorted reduct without assuming EP, even when a has no reduct with exact type A? A negative answer must exclude every such reduct. The infinite stream alone supplies no such exclusion.
