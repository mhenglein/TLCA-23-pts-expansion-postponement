# Where can λd:r.x first fail?

[Issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83) · [Original question](../../../../research/problem.md) · [Earlier test](../Early/README.md) · [Exact checks](../../../../experiments/extra-argument/fixed/Audit.lean)

**The unrestricted answer remains open.** In the fixed system Θ, a positive answer for just one family of seven-node normal products over successful prefixes is equivalent to a positive answer everywhere. The inner lambda has a tagged annotation. Using literal r there instead makes every such first test pass. The subject in the question always uses literal r.

With only e, q and r in the input context, every product reachable at a first failure has at least **nine** nodes. Any normal one has a lambda whose immediate body is an application. These are necessary conditions. There is no asserted failing instance.

## Exact question and notation

Use [Rules](../../Rules.lean), including full compatible β reduction ↠, conversion ≡, ordinary typing D, and typing R allowing only reduction of an assigned type. EP means the historical alternative. Sorts need not be functional. R validity supplies variable and sort judgments. Contexts in prose run from oldest to newest. Lean puts the newest entry first and uses de Bruijn index 0 for it.

Θ is [extend](../../PairWitness/Lift.lean) applied to [Ω](../../Universal.lean) at its distinguished sort e. The old part contains a tagged copy of every finite table on natural numbers. It also has e:e and (p,e,e) for every old p. The extension adds r:r and rules (e,e,q), (q,e,e), (r,q,e). No axiom starts at q. A tagged sort has the form `code a i` for a finite table a and index i. Tags, e, q and r are disjoint.

Fix Γ ⊢R U:p at any sort p. Write N = λd:r.x in Γ,x:U, where x is newest before d. Define the following predicates.

* Ordinary Γ U means N has some D type.
* Answer Γ U means N has some R type in exactly that context.
* Works Γ U is the implication from Ordinary to Answer.
* A successful prefix is R-valid and satisfies Works at each entry in its original position. It can include declarations where Ordinary is false. [priorIff](Sharp.lean) identifies this property with `Prior`, which stores the corresponding sorting facts after weakening.

The question quantifies over the entire context and every ordinary assignment. The R output type is existential. The subject and context stay fixed.

**x can be anywhere in the context.** [position](Position.lean) proves two separate equivalences. In any R-valid Γ,x:U,Ξ the ordinary existence judgment for λd:r.x is equivalent to Ordinary Γ U. Its R existence judgment is equivalent to Answer Γ U. Invert the lambda at the actual lookup and compare the weakened type with a term of sort q. Across each entry, an ordinary demand lowers by [lower](Prefix.lean) and a supplied reduct lowers by [Thin.drop](../../Thin.lean). Weakening proves the converse in both cases. No judgment has to keep its assigned type when moving to a shorter context. [arbitraryPosition](Position.lean) gives the same universal test.

## The seven-node equivalence

Let s be a tagged sort. Use an arbitrary successful prefix Δ ending in k,x. Use any annotation Z scoped before x. The variables k and x in the terms below refer to those last two entries. Write

    H(s)   = Πw:e. k (λd:s.x)
    U(s,Z) = (λz:Z. Πw:e. k (λd:s.z)) x

The test has a **single extra typing premise**, Δ ⊢R U(s,Z):e. Extend Δ by a fresh y:U(s,Z). Ask whether λd:r.y has any R type there. The test ranges over all such inputs. In Lean `call s Z` weakens the abstraction past x. The de Bruijn formula works for arbitrary prefixes. Its typing premise forces the necessary variable positions.

The following universal statements are equivalent by [fixedSharp, sharpCriterion and sharpFailure](Sharp.lean).

1. In every R-valid context of Θ, ordinary typability of N implies R typability.
2. Every instance of the displayed test passes.
3. Every pure type system has historical EP.

By [callExact](Tagged.lean), one test passes exactly when Δ ⊢R H(s):T for some T. Ordinary typability of the tested subject is automatic. H(s) has seven nodes counting all annotations. Its only possible product copies after reduction of U(s,Z) are H(s) itself. The root step exposes H(s), weak-head factorization puts every reachable product below it, and H(s) is normal. No size bound applies to Z, the context or a typing derivation.

Thus **if** EP fails, there is a first failure with this size and one root contraction. [belowSeven](Bounds.lean) excludes fewer than seven at any failure. This sharpness statement is conditional on failure. It gives no existence proof.

### Why the equivalence holds

1. The earlier [demand lemma](../Early/Demand.lean) identifies Answer with an R-sorted reduct U ↠ Y, Γ ⊢R Y:q. In Θ every term of ordinary sort q is a product. The product rules preserve membership of the second input in {e,q}, and joint sorts share that membership. An R sort in this pair always gives e. See [Palette](Palette.lean).
2. Invert the ordinary lambda. Under the two added binders the weakened U is convertible to a q-sorted product. Join the conversion and lower the reduction of U. The resulting product gives a first weak-head exposure. Comparing its domain with the witness under weakening recovers e for the domain. The rules then give ordinary q for **every** product reduct. The original U has R sort e. At any exposed product, even one arbitrary R assignment gives R sort q by the same domain comparison. Thus Answer is equivalent to **some product reduct having any R assignment**. No ordinary strengthening or R subject reduction is assumed. See [Exposure](Exposure.lean).
3. In the test, ordinary subject reduction gives H(s):e. Its e domain allows the alternative sort q. Apply step 2 and normality. This proves the pointwise test and the easy universal direction.
4. For the converse, the [C047 reduction](../../PairWitness/Calls.lean) supplies two convertible declarations V:q and U:e with R typings in Θ. In its notation V is the box of I, U is a hidden product, and one step from I to the instantiated body supplies conversion. It suffices to get N in Γ,x:U. Package the two declarations and the rule (r,q,e) in **one** R judgment for Πd:r.V at sort e weakened past x:U. This is the instance of `Need` used by [sharpCriterion](Sharp.lean).
5. [Finite support and numbering](../../FiniteTable.lean) transfer that judgment to one finite table. Conversion transfers separately by changing sort symbols. The decoding must restore only the context and N. No exact type recovery is required. Embed the table as one tag in Θ. Every declaration sorted in that table is successful for the external r, since a tagged sort cannot also be e or q. Insert k:(Πd:s.V) → e immediately before x. This declaration is an actual product, so it too is successful. Form U(s,Z) using the appropriately weakened V for Z. Only the *inner* lambda uses the internal rule. The rules (p,e,e) let the outer expression return external e. At the application, reduce the two assigned types to a common reduct. It need not be sorted.
6. An answer types H(s). Remove w and invert the application and lambda. The variable type reduces from the weakened U. Drop d, x and k from the sorted reduct to obtain a reduct of U at the sort required by the recovered rule. Rebuild λd:s.x in the tagged context without k. The recovered rule and sort can differ from those initially used. See [packTagged and fromTagged](Tagged.lean).
7. Project the extension back to Ω. Normality fixes the inner subject. Select the finite table and use [reflectExtension](../../Guard.lean) to remove other symbols. Decode back through the finite numbering. Now the inner annotation has become the original r. Apply the demand lemma and [exactTest](../../PairWitness/Terminal.lean). This proves the hard implication without treating a prefix successful at external r as successful for internal sorts.

The simpler [sevenCriterion](Seven.lean) uses literal r also inside the product and drops the successful-prefix premise. At first weak-head exposure of this literal product, [previous](Previous.lean) gives exactly the preceding variable's answer. The forward implication uses factorization. Any full reduction to it suffices in the reverse direction. Adding a successful-prefix premise to this literal test would make it automatic.

## What a first failure must contain

* [Prefix](Prefix.lean) lowers an ordinary q demand across weakening. Join the conversion, lower the reduction, and compare domains again. This makes old answers available for arbitrary variables, including those under new product binders.
* [Returns](Returns.lean) allows arbitrary applications and products when every lambda returns a variable with binder annotation r or e. The variable can be local or the binder itself. Normalize this fragment by syntax. A redex returns either its normalized argument or an older variable. For a normal product the domain is stable when added to the prefix. Invert each lambda and use the earlier answer only when the rule needs q. Hence a first failure cannot have **any** product reduct in this fragment. The rest of the context need not normalize. In particular a chain of the literal projection tests cannot create a first failure.
* [Bodies](Bodies.lean) goes further when the required sort is e or q. A variable uses the prefix. A sort or product has a literal sort available. For a lambda recover its assigned product before reductions and use step 2 above. The missing body case is an application. The predicate `Shape` checks every lambda body and binder domain, with a separate rule for products whose codomain has no lambda.
* [Three](Three.lean) maps every old sort to e, keeping q and r. This preserves the rules. For every translated product the second input is e or q. If the context uses only these three symbols, translation fixes it. Ordinary derivations may still use any symbols of Θ. At a first failure no mapped product reduct can satisfy `Shape`. Every sorted product of fewer than nine nodes satisfies that check. A normal product of any size satisfies it if no lambda has an application as its immediate body. This proves [firstThree and threeContext](Three.lean). A prior failure elsewhere in the same context would invalidate the first-failure argument.

## A separate sufficient condition for arbitrary specifications

For a normal term, [Check](Restore.lean) forbids a lambda argument on the outer application chain of any lambda body. For instance λx:A.f (λz:B.z) fails. A lambda argument elsewhere is allowed. A prepared context has an R-sorted normal reduct for each declared type at lookup.

[restore](Restore.lean) recovers an R assignment at a reduct of the ordinary type for any checked normal subject over a prepared context. On the restricted application chains it also obtains a normal assignment with a sort or a literal sort. Substitution of a normal argument that is not a lambda creates no redex. [NF.retype](Normal.lean) gives a sorted normal type every sort it receives ordinarily. These two facts justify abstraction. They do not assume general normalization.

If each declaration has a checked normal reduct, induction prepares the context and proves the fixed-subject implication. Normal reducts of fewer than nine nodes suffice. With that bound on earlier declarations, a normal product reduct of fewer than eleven nodes suffices for the last. See [Bounds](Bounds.lean).

A failed literal seven-node test forces a strictly earlier declaration with **no R-typable normal reduct** in its original prefix. Every normal reduct of that declaration fails Check and has at least nine nodes. It might have no normal reduct. [Obstruction](Obstruction.lean) does not infer divergence from failed restoration.

## Verification and scope

The core proof revision is `0b3e029b31cb77eb7ceaeeb2ed8a95cf3f3a6afb` on the [issue 80 base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5bb8e27f2d26bb9c64f776dc225a81e0aa7074e7). The only earlier extra-argument imports needed here are [Short](../Early/Short.lean) and [Demand](../Early/Demand.lean). The proof files do not import the stream construction. No shared audit or research record is changed.

Run from the repository root with Lean 4.33.1 and Python 3.12.

```sh
LEAN_NUM_THREADS=1 python3.12 experiments/extra-argument/fixed/check.py
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output /tmp/tlca-83-fresh-receipt
```

Use a new output directory for the last command and a clean committed tree. The [scoped runner](../../../../experiments/extra-argument/fixed/check.py) builds the dependency chain, checks statement examples and all 107 public theorem axiom sets, and runs leanchecker on 15 modules. It allows only the exact per-theorem subsets of propext, Classical.choice and Quot.sound. [Controls](../../../../experiments/extra-argument/fixed/Audit.lean) include a typed tagged instance which succeeds outside Returns, a valid context where the ordinary premise fails, a normal R-sorted nine-node term failing Check, and a nine-node three-sort product failing Shape despite having R sort q. A failed syntax test alone gives no counterexample.

The [raw probe](../../../../experiments/extra-argument/fixed/probe.py) groups ordered syntax trees through 11 nodes by constructor and Boolean properties, with one variable leaf and one sort leaf. Its sort filter only excludes impossible syntactic cases. It also enumerates two steps with a changing annotation under the outer lambda. [Recorded output](../../../../results/extra-argument/fixed/probe.json) includes a source digest. This probe does no type search. Bounded misses are UNKNOWN. The mathematical bounds come from Lean.

**Remaining question.** For a single finite table, given the packed judgment in `Need` and V ≡ U, can one always get an R assignment for the inner λd:s.x? Inversion asks for an R-sorted reduct of U at some sort compatible with a product rule for s. A proof uniform over those tables would settle the original question. No such proof or typed failure is supplied here.
