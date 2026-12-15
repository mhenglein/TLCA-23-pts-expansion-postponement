# Can head evaluation force an infinite series of missing codomain sorts?

14 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7717599604) · [Problem](../research/problem.md)

**Historical EP is open.** The [head test](#a-check-using-only-head-evaluation) gives a sufficient counterexample criterion in every pure type system. Start at an ordinarily sorted term reaching a product. Inspect the codomain of its **first** product. Require Πk:Z. k (λh:X. h a) or Πk:Z. k (λh:X. (I(Y) h) a), where I(Y) = λz:Y.z. Continue at X in the first case, at **both** X and Y in the second. If there is no finite mismatch anywhere, the first product has no reduction-only typing. I have no such input. The source tests below rule out whole classes, even allowing diverging annotations. The [delayed example](#falsification-by-a-typed-delayed-computation) explains why the time of exposure matters.

## Plan before investigation

An ordinary typing would suffice for most head computations. Work first with [C040](../research/claims/C040.md)'s finite records and [C046](../research/claims/C046.md)'s obstruction. In an exposed product a direct call h a under λh:X.b requires the first product of X. A new call (I(Y) h) a can appear when I(Y) = λz:Y.z is supplied for u in (u h) a. Its occurrence is new even though X and Y are convertible and ordinarily sorted. The first test is [Q036](../research/questions/Q036.md). An infinite typed family of that exact shape with the specified starting sort would refute EP by [C020](../research/claims/C020.md).

Try tracking a demand from the consumer back through the assigned types in the original ordinary derivation. Check when the input to the identity first has to be a product, whether this information can be recorded before substitution and what happens when the written type differs from the demand. Test conversion against [C038](../research/claims/C038.md). For a positive proof the intended destination is to show that every unavoidable sorting request of [C081](../research/claims/C081.md) descends through a finite record. Excluding particular head paths would be only a step. Stop after at most eight unsuccessful tests.

## A restriction on the finite source

Write ⇝ for zero or more deterministic weak-head steps, contracting only at the root or in function position. In particular a product, lambda, sort or variable head is final. Call Y ready if Y ⇝ P for a product P. Use I(Y) = λz:Y.z literally, up to bound names.

**Source theorem.** In a finite ordinarily typed W, inspect every literal I(Y), including those in annotations. At each occurrence start weak-head evaluation of Y in its written scope. Mark the occurrence if evaluation stops at

    v a₁ … aₘ

with m ≥ 0 and v bound somewhere in W on the way to I(Y). The binder can be a lambda or a product. It cannot be the z of this identity. An ambient variable of W does not count. If there are **no** marked occurrences, there is no infinite C046 Project path from W. In particular there is no infinite [Q036](../research/questions/Q036.md) family starting with W, even with an ordinary rather than reduction-only starting judgment.

A Project step exposes the first product of the current term, enters any λh:X.b anywhere in that product and selects either of the following.

* At an occurrence of h a in b, select X.
* At an occurrence of (I(Y) h) a in b, select Y in its actual scope.

In each case h refers to the displayed binder, possibly through other binders. Computation does not enter the product before this selection. This is the auxiliary projection of [C046](../notes/wrapped-calls.md). Q036 writes the selected X again as the identity annotation, up to weakening. Thus its sequence gives a Project path, retaining weakenings. The theorem also excludes matching chains as in C046 by the same suffix and renaming argument there. It does not replace Y by an arbitrary convertible X.

The check on the source is a mathematical condition. It need not be decidable, since divergence also avoids a mark. It covers all terms with only product annotations on identities, even when those products contain variables. It also covers ready computations with no normal form. Closed identity annotations cannot give marks. No constraint is placed on the annotations of other lambdas.

### Proof by records

Fix the ambient variables as constants throughout this proof, shifting them past any new binders. Say an expression is stable at the head if it is ready or if **no** replacement of the local variables, leaving these constants fixed, makes it ready. This is a condition on a particular annotation, independent of typing. It persists after any such replacement. Every unmarked annotation has this property. Indeed, every existing head step is preserved by substitution. An infinite head computation stays infinite. A final lambda, sort or ambient variable head cannot become a product. The remaining final form besides a product is precisely the excluded local head. Equivalently if a nonready annotation becomes ready in any instance, the open computation must have stopped at one of those local heads. This last implication alone suffices.

Use inductive records as follows, working in the scope of each subterm.

1. Store records of all immediate subterms. Variables and sorts need no children.
2. At λh:X.b store for each selection in the two bullets above, **in this very syntax**, a head path from the selected annotation to a product together with a record of that product.
3. At a literal identity I(Y) additionally require stability at the head for Y and, if Y is ready, store a path to its first product and a record of that product.

A record is finite. Its extra children involve no recursion on future untyped terms. Weakening past more local variables preserves records by induction. No fresh binder can acquire a use from a weakened variable. For the stability clause compose substitutions with the weakening.

**Substitution.** Simultaneous replacement of the locals by expressions with records, into any new local scope over the same constants, preserves records **provided the resulting subject has an ordinary typing**. Induct on the source record. Lift under binders by weakening the images and fixing the new variable. Head paths and their recorded products transport to paths and recorded products by the induction hypotheses, even for extra children under further binders. A lambda which becomes a literal identity was already a literal identity. An older image cannot equal the newly bound variable. Hence clause 3 persists, including its condition for a new product request, by stability.

At a direct call the application and h were already present. At a wrapped call both applications and h were present. An old image cannot contain that h. If the identity's lambda was present it was already an identity. Otherwise an old variable has received a literal I(Y). Clause 3 for the image supplies a product record **if Y is ready**. Here the typing qualification is essential.

Represent ambient constants by variables in the typing. As in [C046](../notes/wrapped-calls.md#3-proof-by-conditional-records), generation supplies typings for the subterms. At a newly wrapped call, reduce I(Y) h in the ordinary typing, or invert its application and the following one. Identity generation and product injectivity force Y convertible to a product, hence ready by confluence and weak-head standardization. For an old extra child the selected annotation after replacement has a typing by generation, and ordinary subject reduction gives the typing of its first product. This supplies the typing parameter in the induction at **every** extra child. No subject reduction for R occurs here. For mere weakening the new wrapper case is absent.

**Head evaluation.** A head step on a typed term with a record preserves the record. At the root use substitution on the recorded body with the recorded argument, and ordinary subject reduction. Under function application use generation and induction on the location of the step. Iterate. The substitution proof did not invoke this result.

**Construction and descent.** Construct a record by induction on the original typed syntax with no marks, keeping the same constants throughout. Ordinary generation types the parts, including annotations. Direct calls force readiness of X by variable generation and product exposure, undoing weakenings on the raw head path. Wrapped calls force readiness of Y as above. Each requested annotation already has a record as an immediate or deeper subterm. Apply the head evaluation result to get the extra product record. The identity clause works the same way using stability of its original annotation. This constructs all required children without calling the construction induction on the new product.

If W has a first product, transport its record to that product. Each next selection anywhere there comes with a **strict subrecord** for the next first product, by clause 2. Weak-head determinism identifies the product with the one used on the path. An infinite sequence contradicts finiteness. If W has no first product there is no first step.

## Which identities can be responsible?

Three refinements let us restrict the source test. All are about the syntax of the **original** W.

* Label an ambient variable or a variable bound by a product rigid. Label a variable bound by a lambda flexible. Require a mark only at a flexible head. Indeed, let the substitutions above map rigid variables to rigid variables, lifting by a rigid variable under a product and by a flexible one under a lambda. Only a flexible variable is replaced at a head contraction. Thus all the arguments above still apply. These labels are not used to infer any ordinary type or constrain any path once accessibility is known.
* Start inspection in active mode. In an active application inspect both parts actively and flag the argument position. In an inactive application inspect both parts inactively and do not flag either. In a product inspect both parts inactively. In any lambda inspect the annotation actively, and the body in its parent's mode. Only identities **at the root of flagged arguments** need the extra test. An identity already written in function position in (I(Y) h) a has its annotation requested by the use, even without that test.
* In particular a closed computation which contains identities solely in a product's inactive part, outside reactivated annotations, cannot start a matching infinite chain. The antecedent does not require normal forms for any of its types.

To check the mode refinement use ordinary records in the two modes and enhanced records at flagged arguments. An enhancement consists of the active record and clause 3 if the whole argument is an identity. Substitution for flexible variables now receives enhanced images. A new variable is an enhanced image for itself. An active record forgets to an inactive one. An enhancement therefore supplies either kind of record at a variable, and supplies clause 3 when the variable itself was flagged. Under lifting it is enough to weaken the enhanced images. A new wrapper uses the enhanced image, even in inactive code. All selection records require an active record of the product. Every lambda annotation has its active record available for construction. Under an active head step a root contraction has exactly the enhanced argument needed for substitution into the active body. A step in function position retains the untouched enhanced argument. No head step is needed on an inactive record.

## Following the source of the type itself

A separate test admits even I(X) with X flexible. In this test keep the modes and rigid labels. Call a rigid variable or a literal sort an atom. For a term t use the following condition for each n ≥ 0. Append n distinct fresh rigid variables to t and take weak-head steps. If a flexible variable v reaches the head with spine w₁ … wₖ, all wᵢ must be atoms. The empty spine passes. A different final head or divergence also passes.

**Second source theorem.** Suppose every flagged argument t satisfies this condition. If such an argument is literally I(Y), impose the same condition on Y as well. Then the no-infinite-Project conclusion holds. Consequently an infinite matching sequence requires **both** a flagged identity with a flexible head in its annotation as above **and** a failure of the new condition. These can be at different positions.

The quantifier on n is harmless for the following reason. Once the head computation with a given number of arguments stops anywhere other than a lambda, appending fresh variables cannot cause any further contraction at the head. The old computation just carries the extra arguments. Thus the first non-lambda result decides the condition. Infinite continuation through lambdas or infinite head evaluation does not falsify it. This gives no effective bound on when to stop looking.

### Proof

Replace the stability requirement of the enhanced record by the following two items on t. If t is I(Y), require both items for Y too.

1. The new condition holds.
2. If t applied to n fresh rigid variables reaches a product, record the head path and an active record for that product, under those fresh variables. There is at most one such n by the preceding observation.

For these records a simple change can replace rigid variables by atoms and rename flexible ones to flexible ones. It preserves records without a typing hypothesis. The old calls persist and none arise across a boundary. Neither a new identity nor a new head redex can be created. The complete head computation with fresh variables is just the changed computation, including at a rigid head, which might now be a sort. At flexible heads atoms stay atoms. Thus the condition persists and all product requests are old. Induct on the recorded children. No general substitution theorem is needed for this special case.

General substitution is as before with enhanced images for flexible variables and rigid renamings. Check the changed extra items at a flagged nonvariable or an identity annotation by considering the **old** head path with n fresh variables.

* An old product uses the record induction. The required typing of that product in the new scope is available by forming the open application to fresh variables in ordinary typing. For each argument, reaching a product at the end forces a lambda before consuming that argument. Lambda generation gives a sorted product convertible to the assigned type of the prefix. Convert the **unreduced** prefix to that product, weaken and apply it to the fresh variable at the domain. Later declarations may depend on earlier ones. Finally use ordinary subject reduction. This also works for the empty list.
* Divergence persists. A lambda, rigid head, sort or an application blocked on a product cannot turn into a flexible head or an exposed product by the substitution.
* At v w₁ … wₖ with v flexible, all arguments are atoms. The new term at this point is the enhanced image of v applied to these atoms, allowing their rigid renamings. Use its extra items with k fresh variables instead. Replace those variables by the atoms using the **simple change** just proved. This gives exactly the required head observation and, for a product, its record. In particular, we do not run the general substitution theorem on a record obtained by a new head computation.

A flagged variable simply takes its enhanced image. An identity newly used in a wrapper has the required product record at n = 0, using ordinary typing as in the first theorem. This completes substitution. Head preservation follows as before. In construction, when a fresh-variable test reaches a product, append the fresh variables with their trivial enhanced records to the active record already constructed for the term. Use the same ordinary generation argument to type this computation and head preservation to obtain the requested record. For a tested identity annotation take its active record from the lambda. Hence the induction is finite, and the same strict descent proves the assertion.

## The stronger requirement on every reduct

The source tests actually apply to [Q018](../research/questions/Q018.md), whose two annotations may be **different reducts** of the next stage. To see this, let Wᵢ be closed and take the [Follows](../formal/FrontierResearch/DescentTest.lean) hypotheses of C020. Ordinary sorting and exposure of a product suffice at W₀ for the following necessity argument. No later Wᵢ is assumed typable.

Start at **any** reduct of W₀. It is ordinarily sorted and reaches a product by confluence. In general, if the current ordinarily sorted term is a ready reduct of Wᵢ, take its first product. By Follows its codomain reduces **from**

    Πk:Z. k (λh:X. (I(Y) h) ★)       with Wᵢ₊₁ ↠ X and Wᵢ₊₁ ↠ Y.

In every reduct of this pattern the application headed by k survives. In its lambda body h is applied either directly or through the surviving identity with reduced annotation. This is [C020's syntax check](../formal/FrontierResearch/Forcing.lean). Project to the current X in the first case and to the current Y in the second. The selection is a reduct of Wᵢ₊₁ in both cases. Closedness makes the extra scope harmless. It has an ordinary sort in its actual context and is ready by the call, so the construction continues. This gives an infinite Project path. Consequently:

* **Every reduct of W₀** violates both source tests. At every such reduct some flagged literal identity has an annotation evaluating to a lambda-bound head. Also, some flagged argument or the annotation of a flagged identity, tested at fresh variables, exposes a flexible head with at least one non-atom argument.
* At every later Wᵢ there exists a ready, ordinarily sorted reduct in some context by i steps of the construction. Every reduct of **that** term violates both tests. For an untyped Wᵢ this implies cofinal violations by joining each request with the reached term. We do not infer an ordinary typing of Wᵢ by expansion.
* For Q036 all stages have the indicated typings in some context by generation along the exact displays, and Follows holds by [head factorization](../formal/FrontierResearch/TwinStream.lean). Hence the two obstructions persist at every reduct of **each** stage. In particular an arbitrary sequence of internal contractions cannot permanently remove either one.

This avoids trying to follow a choice of the first product through an arbitrary conversion. A direct or wrapped call forces the next readiness independently at each step. The stronger persistence conclusion concerns Follows, not an arbitrary Project path or all C081 traps.

## Control and a narrower inspection for Follows

Even persistent failure of both tests so far is insufficient. In ★ write

    D = ΠX:★.(X → X) → ★
    M = λX:★.λf:D.λg:★→★. g (f X I(X))
    T = ΠX:★. D → (★ → ★) → ★
    W = Πp:T→★. Πk:((p M → p M) → ★). k I(p M).

Here f X I(X) means applying f to X and then to I(X). All displayed terms are normal. The body of M has literal R sort ★ by two variable calls and the identity introduction. Each required product is sorted by formation, giving M:T. Thus p M has R sort ★, the last identity has R type p M → p M and W has R sort ★. The earlier inspection activates p M in the last identity annotation and flags M. In M it flags I(X) at a flexible head X and flags f X I(X) with a non-atom argument. As pointed out in review, there are first selections inside M at f X and at the use of g. They lead to D and ★ → ★, both normal and containing no lambda. No second selection is possible. The extra syntax in this example should never have been needed to answer a Follows challenge.

For Follows only, both necessary conditions still hold with the following **smaller** inspection. Here a demand means a specified position for the syntax check, without taking any reductions before inspecting it. Start in state S and keep rigid and flexible variables as above.

* **S**, a computation. At an application inspect the function at S and flag the argument, inspecting it at S, C and L as well. At a lambda inspect only its body at S. At a product inspect only its codomain at C.
* **C**, a possible codomain. Inspect only a literal Πk:Z. k d, continuing at d in state L.
* **L**, a possible argument in that display. At λh:X.h a inspect X at S. At λh:X.(I(Y) h) a inspect Y at S. Here the displayed application is the whole body and a is arbitrary. There are no other continuations in this state.
* At flagged arguments use either of the two earlier tests, in separate arguments. In both versions additionally inspect the annotation of a flagged literal identity at S. Unmentioned cases have no continuations.

In particular neither product domain Z nor the annotation of an unused identity in L creates work. W in the control has no flags in this inspection.

**Verification.** Use inductive records for the three states, with children just as specified. An L selection includes an extra S record for the first product of the selected annotation. A flagged record includes S, C, L and the relevant extra items, using S for each required product. The tests with fresh variables use the S record of the tested term, and the one at an identity annotation uses its separately required S record.

For substitution supply flagged images at flexible variables as before. In S use the constructor cases. In C a newly matching whole product could come from a variable, which already takes a flagged image. In an old product k is fresh. The application k d cannot be supplied from outside and its head must already have been k. In L a supplied whole lambda is handled at the variable case. Otherwise the direct call reflects through substitution, and a new wrapper has the earlier explanation by a supplied identity. Its written annotation takes both S and the product record from that image. The ordinary typing needed in these cases follows by generation inside the selected position, including inside an identity when present. No induction is required on ignored subterms. A literal identity at a flagged position which was a variable takes the enhanced image. All other extra items transport exactly as before. For the simple changes of the second theorem use the same cases without new wrappers. Head preservation uses only S on the root, its function and its lambda body, and the flagged argument. Construction is by subterm induction with these states, building the constituent records at a flagged position before its extra items.

In the descent every Follows head product hands its codomain to C, which necessarily finds the application and hands the argument to L. The next first product has a strict subrecord by the L selection. Thus the contradiction and the persistence argument apply with these fewer flags. This inspection is specific to the indicated pattern and is not claimed for arbitrary Project paths.

## Reversing the narrow test

There is a converse for this particular inspection. It gives a sufficient syntactic criterion to **refute** historical EP. No term meeting it is known here.

Work in any specification. Start with Γ ⊢D W:s and W ready. Write P for its first product. Start the smaller inspection in S. Say W is persistent if **every** compatible reduct, including W, raises at least one flag. There is a short finite check for a flag in any given term. Stop with success at once at an application in S. At a lambda in S inspect only the body. At a product follow C, then L, then S at the selected annotation if those transitions exist. Stop with failure in every unmentioned case. Thus this check has no head evaluation, type comparison or search for records. Quantification over all reducts is a separate unbounded requirement.

**Theorem.** Persistence implies that P has no R typing at any assignment, even in any context. By ordinary subject reduction Γ ⊢D P:s. Since s cannot reduce, the last expansion of historical EP cannot help. In fact each product reduct of W lacks any R typing. We require neither closedness nor a specified product domain, output sort or actual argument in the repeated calls.

**The recursive property.** Let V be any persistent ready term with an ordinary sort in some context. For every product V ↠ Πr:A.B, the syntax of B must be

    Πk:Z. k (λh:X. h a)      or      Πk:Z. k (λh:X. (I(Y) h) a).

Otherwise there is no flag there. In the direct case X is persistent, since any reduct of X may be taken at just this occurrence, and there is no other branch for finding a flag. In the wrapped case the same holds for Y. Contract the wrapper in place to see that X too is persistent. All the indicated annotations have ordinary sorts in their actual scopes and are ready, by generation and ordinary subject reduction as before. This reasoning can be iterated with fresh local variables at every level.

**Why a finite typing cannot get through.** Use the trace of [C020](../formal/FrontierResearch/Descent.lean), allowing every sort as a leaf. A trace follows the codomain of a product and the argument of an application. At λh:X.b it takes an R typing of b:E under a last declaration h:X and continues at Πh:X.E. Count one at that move and zero elsewhere. Every R proof supplies a finite trace. Induct on the proof, carrying the trace statement under variable renamings preserving the R declarations. This handles weakening by composition, product formation by extending the renaming, and abstraction by transporting the body typing and following the smaller formation proof. Application follows the argument premise and assignment reduction does nothing. The axiom case uses a sort leaf. No property of the table of rules is needed.

For every n, simultaneously for all such V, every raw substitution σ, every Vσ ↠ Πr:A.B, every raw d and every B[d/r] ↠ C, **any trace of C costs at least n**. No ordinary typing is required of the instances. Prove this by induction on n.

Zero is immediate. For n+1, expose the first product of V **before substitution**. Its substituted product is the first one of Vσ. By [head factorization](../formal/FrontierResearch/TwinStream.lean) it reduces to the product in the challenge. Thus C is a reduct of an instance of the displayed codomain. Its k, application and lambda survive. There is either a direct call with annotation X′ or a wrapped call using I(Y′), with X′ and Y′ reducts of the corresponding instances of X and Y. Reduction in the last argument makes no difference.

Follow the trace to the lambda. It costs one and requires a body assignment E by R. Invert its last application. In the direct case the product assigned to h reduces from the weakening of X′ by variable generation. In the wrapped case the product assigned to I(Y′) h reduces from Y′. Indeed the body of that identity is its own variable and can only receive reducts of the weakened annotation. Invert abstraction, application and trailing assignment reductions, then plug h for that variable. Thus in either case we have a product exposure of a substitution instance of the **original** persistent X or Y, allowing the extra weakening. The type E is a reduct of its codomain instantiated with the argument in the body. Apply the induction hypothesis at that annotation, with the actual substitution and argument. The continuation of the trace visits E and costs at least n. This proves the bound. The use of arbitrary substitutions is what permits dependent domains and different local contexts.

A trace of a product reduct of W would give one of its codomain. Choose identity substitution and put the new bound variable back for itself, weakening the older variables first, to obtain the same codomain in the bound. More explicitly, weaken W by one variable, expose the weakened product and instantiate its codomain by that variable. Taking n larger than the trace cost is impossible.

**Consequences.** With the same starting hypotheses these three conditions are equivalent.

1. Every reduct raises a flag.
2. Every reduct has a flagged identity whose annotation reaches a lambda-bound variable head.
3. Every reduct fails the fresh-variable test on a flagged term or on the annotation of a flagged identity.

Either of the last two plainly implies the first. For the converse every reduct is again ordinarily sorted, ready by confluence, and persistent. The recursive property gives an infinite sequence of the narrow selections from that reduct. Either successful record construction would exclude this sequence. The equivalence gives a way to falsify persistence by inspecting one suitable reduct, without having to decide if the inspection can be made entirely flag-free. Q018 supplies condition 1 by the argument above. The implication to failure of EP is sufficient, with no converse for EP asserted.

### A check using only head evaluation

There is an equivalent condition with no quantification over arbitrary reductions. Starting at W, expose the first product and check for the displayed codomain. A mismatch is a finite escape. In the direct case continue at X. In the wrapped case give the node **both children**, X and Y in their respective scopes. Test for the absence of any finite escape in this finitely branching tree. Every requested first product exists by the ordinary typing and readiness argument. The tree can have infinitely many different labels.

Persistence implies this condition by the recursive property. Conversely, suppose no escape is possible. For any proposed flag-free reduct V of a node, readiness forces V to be a product, since a nonproduct reduct of a ready term has to be an application. By head factorization V reduces from the node's first product. It still has the displayed pattern, possibly with a wrapper removed. Its selected annotation would be a flag-free reduct of one of the specified children. It is a **proper subterm** of V. Induction on the size of the proposed flag-free reduct rules this out. This also explains the need for both children when the annotations differ.

The tree condition remains true under **arbitrary raw substitution**. Transport each computed head path and the displayed call, lifting the substitution under its binders. The same selected children are now instances. This argument requires neither typing of the images nor a uniform bound on the head computations. Thus all instances are persistent. Also, as noted in review, the trace proof above excludes every R typing of every product reduct of every instance, and every R typing of any reduct of its codomain after any instantiation. To recover the codomain itself just compose the initial substitution with weakening before supplying the fresh variable.

A possible finite negative certificate would consist of a nonempty finite list of ordinarily sorted ready templates. For each first product supply the displayed pattern and exhibit each required child as a raw substitution instance of a listed template. Composition of substitutions then gives no finite escape, which would refute EP already at the first product of any template. Checking a finite number of levels without this closure does not suffice. In particular the [C020 finite family](../research/claims/C020.md) permits arbitrarily many levels but has a last stage.

Every directed cycle of such a finite certificate would have to visit a wrapped node. A cycle consisting solely of direct calls could be followed indefinitely from the ordinary typing of its first template, by composing the substitutions. This contradicts C040. In fact on **every** infinite branch of a successful tree there must be arbitrarily late wrapped calls. Otherwise at the start of an all-direct tail we would again have an ordinary typing by generation and the same contradiction.

### Falsification by a typed delayed computation

Allowing head steps **inside the codomain** before checking its shape breaks the criterion. In ★ use [C018](../research/claims/C018.md)'s indexed seed with operator

    G = λt:★. Πk:(((★ → t) → t) → ★). k (λh:★ → t. h ★).

Under t:★ the call h ★ has assignment t, sorted by lookup. Thus the inner lambda has exactly the type (★ → t) → t. Application and product formation give G:★ → ★ in R. With this G in the handler, take the unnormalized C018 stages Tᵢ. The [same two head computations](../formal/FrontierResearch/TwinTest.lean) use no reduction in G and give

    Tᵢ ⇝ G Tᵢ₊₁ ⇝ Πk:(((★ → Tᵢ₊₁) → Tᵢ₊₁) → ★). k (λh:★ → Tᵢ₊₁. h ★).

Here T₀ has R sort ★ by the C018 open seed typing and exact substitution of G. Put Vᵢ = ★ → Tᵢ. These terms are closed. They pass the relaxed check forever, by first entering the codomain and computing there, then selecting Vᵢ₊₁. But V₀ is already its own first product and has R sort ★.

In fact **no reduct of any Vᵢ is persistent**. If there were one, choose a smallest such reduct among all indices. It is literally a product. To raise a flag it must already have the displayed codomain shape. Its codomain is a product reduct of Tᵢ, so by head factorization it reduces from the computed display above. In particular the lambda body remains a direct call and the selected annotation is a reduct of Vᵢ₊₁. It must be persistent, since otherwise we could clear the only possible flag branch by reducing that annotation. This contradicts strict subterm size. Thus no term convertible to any Vᵢ is persistent either, by confluence. This uses the same finite common-reduct principle as [C038](../research/claims/C038.md) but follows the lambda annotation inside the codomain.

## Status

Informal proof, with independent adversarial review of the record inductions, Follows application, control, trace obstruction, head test and delayed example. The earlier control was corrected during review to account for selections inside M. The central criterion applies to arbitrary specifications, sorts and contexts. It gives neither a concrete persistent input nor a transformation of arbitrary [C081](../research/claims/C081.md) traps into persistent inputs. Historical EP remains open.

I stop this approach at the boundary between an open type parameter and an actually supplied function. Tracking just the receiver observes a product up to conversion. Tracking the written identity gives a product record when its annotation is stable, and the fresh-variable test handles some further supplies. Neither controls an open flexible head supplied with computational arguments. Ignoring the time at which the product becomes visible would admit the delayed example. The next decisive question is whether some ordinarily sorted ready term passes the head tree with **both** children at each wrapper, in particular via finitely many templates closed under actual child formation. Failure to find such templates would not rule out infinite trees.
