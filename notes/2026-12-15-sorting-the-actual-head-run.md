# Sorting a term without changing the observed head run

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7724396054) · [Problem](../research/problem.md)

## Plan before investigation

The [receiver test](2026-12-15-supplying-an-argument-last.md#seventh-test-keep-only-receivers-actually-used-by-the-head-tree) uses a different supply to force a lost sort at an actual label. Try instead to keep the real argument and all the observed displays. Can a binder supplied with an identity in this role ever also be observed as a receiving lambda? Use the answer to try to repair the open typing with those observations unchanged, then pass the actual supplies. Test both the introduction and the return under product parameters. Compare the [head test](2026-12-14-head-provenance.md), [paired binders](2026-12-14-head-test-limit.md), [direct descent](../research/claims/C040.md), [selective labels](2026-12-15-use-both-annotations.md#third-test-find-the-two-failures-at-one-actual-call) and [C089](../research/claims/C089.md). The original target is uniform dependent transport for historical EP. Stop this route within eight unsuccessful tests.

## First test. Two incompatible uses

Let P be success of the full two-branch test. Thus after weak-head evaluation to the first product its literal codomain is

    Πk:Z.k (λh:X.h a)      or      Πk:Z.k (λh:X.(I(Y) h) a) ,

where I(Y) = λz:Y.z. Require P recursively at X or at both X and Y respectively, at every finite depth. Use labels of the original input on the binders and application nodes, copied through substitution. A retained occurrence in an inspected product is an instance of an original occurrence. Head evaluation never reduces under a retained constructor. Product variables are not supplied during this run. Upon entering an annotation keep the enclosing names free, changing names to prevent capture.

Suppose W is ordinarily sorted with P. At an actual wrapped display suppose the original receiving lambda was

    λh:X₀.(u h) a₀

with u bound by an earlier lambda λu:T.b. Then **no raw substitution instance of T can have P**, including in a different branch. The claim concerns this written declaration, without any transformation. It holds in any specification.

Indeed open ordinary typing gives consecutive product exposures

    T ⇝ Πz:D.B            B ⇝ Πy:E.F .

For the second, the open application replaces z by a fresh variable h. Ordinary comparison with the required second product forces the exposure at B itself. As in the [actual substitution argument](2026-12-15-supplying-an-argument-last.md#the-actual-earlier-substitution-loses-an-equality-test), the image of u in the actual use is I(Y) and the corresponding substitution σ of prior names gives

    Bσ ≡ Y

in the appropriate weakened scope, by identity generation. The child Y has P. In particular **its** first product has a literal product for its codomain.

If some Tτ had P, its first product would be the indicated one after τ. Thus Bτ would already be a product with body y applied to one argument. The head path from B to its product survives τ, so B was itself a literal product. In its body F, the applied y could not have been supplied from outside its binder. Hence F already had the form y d. But Bσ then has a rigid application for its body. It cannot convert to a term with a first product having a product for its body, by confluence and product reduction. This is the contradiction.

Consequently λu:T.b cannot itself be a receiver in any displayed position of this run. It also cannot be the written identity, since its body contains the indicated use of u. Its annotation is never selected. One may replace this domain by an ordinarily sorted convertible domain, using ordinary context change, without changing any of the required observations. To see the last statement compare head computations after the same substitutions. An annotation at a consumed lambda is discarded, and a surviving copy matters inside a display only when that annotation is itself selected. Entering other annotations can copy a whole lambda and the same argument then applies at every finite depth. No computation is performed inside an annotation while retaining the lambda.

## Second test. Deliver a term unchanged to a continuation

From here on work in ★. The theorem sought in the next tests is that **existence of an ordinary input with P implies existence of an R-sorted input with P**. It is not enough to reduce to P by compatible reductions in a well-typed expansion. A delayed display can be lost by that procedure. We want all differing computations in an observed position to occur at its head, before its first product. The desired theorem would leave the question of loss at head reduction, even in ★.

We use D for ordinary typing and R for reduction only. A pair at A means an R assignment U ≡ A with U itself R-sorted. The context is R-valid when using actual R conclusions. A full expansion A° of an ordinary term A replaces every variable use with the identity application at the full expansion of its declaration, as in the [previous seventh test](2026-12-15-supplying-an-argument-last.md#preparing-the-declarations-and-the-term). A° is ordinary at a convertible assignment and reduces to A. We need the following uniform version.

**Full expansions.** In any ordinary scope Γ take any map of all its variables into an R-valid Δ giving pairs at their successive specialized declarations. A fully expanded term m° after this substitution has a pair at the specialized ordinary type. In particular a fully expanded type has R sort ★ after this substitution.

Indeed it has J with the empty fixed prefix by the [path test](2026-12-15-supplying-an-argument-last.md#sixth-test-where-can-a-request-first-fail). One may work with all declarations in Γ fully expanded, which makes no difference to the class of maps by conversion. In copies of any earlier domain every path with nontrivial use of a variable has the newly inserted identity's binder on that path. The only variable starts without such a binder are bare arguments with no applications. The same holds in m°. Apply the root request. The statement also works with binders in Γ declared at ordinary convertible types in the target as long as the indicated pairs are given. In particular an R-valid target with convertible declarations supplies the variables themselves.

A term d of ordinary type A is *delivered* by a term c when

    K(A,d) = ΠP:(A → ★). (Πx:A.P x) → P d
    c has an R assignment convertible to K(A,d)
    c P k ⇝ k d

for arbitrary raw P,k, with no computation of d and with the head sequence stopping at that application, even if it could continue. The symbol P in this formula is a bound predicate name. Require the last reduction also under arbitrary substitution on the free names of the code, acting also on d. Any given finite head sequence to the displayed application with fresh variable operands gives this by substitution. An R sorting of the assignment of c is **not** required.

* If d has a pair with actual assignment U, use λP:(U → ★).λk:(Πx:U.P x).k d. The product of its assignment K(U,d) also has R sort ★. At the final application and its result sorting use the exact assignment U.
* For a variable x:A in an ordinary scope there is a single expression delivering x **after every map by pairs**. Use the same formula with A° in place of U and x in place of d. The image of x may have only a convertible R assignment. In k x join domains and preserve P x exactly. For the R sorting of P x join domains once more. A° after substitution has its R sorting by the full expansion property.

Now take c delivering d at A. Let f have an R assignment convertible to Πx:A.B with this product ordinarily sorted. There is a term

    c M f ⇝ f d

with an R assignment convertible to B[d/x]. Use for M the full expansion of λx:A.B. This is a type family in ordinary typing. It has a pair at A → ★. First apply c to M, then apply the result to f. At both applications an R assignment convertible to the ordinary function product suffices. Expose a product, join domains and use the ordinary comparison of the returns. The final comparison is M d ≡ B[d/x]. Again **no R sorting of B[d/x]** is inferred. The construction is uniform over maps by pairs of any extra parameters. Use the indicated full expansion in the open syntax and the same comparison after each map. This operation does not evaluate the family M on the head path.

### Composition in a dependent telescope

Let b be ordinarily typed at T and have a pair there in a closed telescope Γ of R-valid declarations. Here closed means the list starts at the empty context. Local names that need to persist can be included in Γ. Supply successively terms dᵢ having delivery terms at their instantiated declarations in a common target. Then the exact raw instance b[d] has a delivery term at T[d].

Take the pair's actual R assignment U. Abstract the first construction for b over Γ. The resulting closed term has R type ΠΓ.K(U,b), by the product sortings and repeated introduction. Starting at this abstraction, use cᵢ Mᵢ f as above once per supplied term, with f the result so far and Mᵢ chosen for the entire remaining return. In ordinary typing each such product is sorted by substitution. In R the previous assignment need only convert to it. The final assignment therefore converts to K(U[d],b[d]). Apply this last program to a predicate and continuation. Unwind the deliveries at the head, last operation first, then the abstraction with its actuals in order. This reaches the continuation applied to **literally** b[d]. Neither the types written in b nor its subexpressions have been recomputed.

This works also with arbitrary extra parameters in the target when the supplies have uniform delivery terms under maps by pairs. The full expansions of the Mᵢ are made at their ordinary typings with those parameters free. The same finite term and the same head sequence work after each such map. When the delivered result has ordinary type ★ we can run the final code with the constant predicate λt:★.★ and the identity at ★. This gives a term with R sort ★ reducing by head steps to b[d], uniformly as well. The delivered term need not itself have that R sort.

## Third test. What can be used as a supplied value?

The last construction is useful when a typed head computation has generated many copies. In the input syntax give each occurrence t in scope Γ another term t′, ordinarily convertible to t and having a pair in the fully expanded telescope Γ° at its ordinary type up to conversion. These choices need only be made at occurrences used below. The term t′ may also refer to a fixed extra parameter p:Πs:★.s, placed first in the telescope. We can always weaken the original ordinary typings for this. The intended use of p will be to remove dependence on a binder while retaining conversion.

Use a variable in an ambient ordinary context as a leaf. Alternatively, make a finite expression by taking such an occurrence t and giving, recursively, expressions for the variables of Γ, with ordinary typings at the corresponding declarations after substitution. Its original value is t with these images and its new value is t′ with the recursively new images. Supply p by itself. These expressions have no recursion through definitions. They can include weakenings into extra scopes.

**Lemma.** The new value is convertible to the old value, is ordinary at a convertible type and has a delivery term uniform over maps by pairs of the ambient context.

Induct on the expression. For a leaf use the variable case. The ordinary statement follows from ordinary substitution in Γ°, which is legitimate by the conversions and the earlier images. Apply the composition result at Γ° to the chosen term t′, using the earlier delivery terms, including the variable p. Notice the choice of a full telescope *for each separate occurrence*. At a concrete head step a later argument might not be ordinarily accepted before earlier values are substituted. This construction only requires the ordinary typing of that argument **after** those substitutions. It does not demand its R typing even then.

For applicability to a head computation, keep a current original subterm together with such expressions for its enclosing variables. Start with their own names. A push stores the argument with the present images. A variable lookup can use its stored expression. At a beta step supply the next argument in the environment of the lambda body. At descent into a subexpression retain enclosing binders as fresh leaf variables. These operations on finite expressions simply implement ordinary substitution and weakening. For typing, the current expression and arguments expanded by **all** previous images are ordinarily typed by generation and subject reduction. At a contraction ordinary product comparison gives the expanded argument the specialized written domain. On entering a subexpression use ordinary generation in its specialized scope. Thus all the expressions required by a finite computation have precisely the ordinary typing property of the lemma. Pending applications are considered at the expanded terms. No typing of the unexpanded stack has been used.

In particular when evaluating a proper subterm of W with free names still variables, every resulting annotation is a subterm of that proper subterm with such images. A new version of the annotation using the chosen terms for all those occurrences can be reached **at the head** of a uniformly R-sorted term if its ordinary type is ★. The new version may change what gets displayed. We must now choose the replacements to control this.

A useful improvement suggested in review allows merely R assignments convertible to declarations in the **ambient maps**. In declaration order put Â = A°[τ] for a declaration x:A, using the preceding part of τ, and set τx = I(Â) x. For a map σ by such assignments, the composite images (τx)σ have pairs by induction. Indeed Âσ has R sort ★ by the ordinary full expansion property on the earlier pairs, and converts to Aσ since each wrapper contracts. The identity application then gives its image the exact sorted assignment Âσ. Thus m°[τ] works even with the weaker maps. Use these reinforced expansions at the variable delivery annotation and in the discarded families. Leave the payload variable x untouched in k x. This suffices for uniform delivery with those ambient maps. We use only the version with pairs below.

## Fourth test. Separate the special arguments from ordinary applications

Assume there exists an ordinarily sorted term with P and choose W of smallest size in ★, counting annotations and allowing arbitrary contexts. Existence in any table would give existence here by erasure. No proper subterm of W has P in its own open scope, by generation and minimality. Nor does W contain a literal redex I(Y) d anywhere. Contraction strictly shortens the syntax, preserves ordinary typing and preserves P by [the two-child reduction argument](2026-12-15-opening-a-head-proof.md#a-finite-minimization).

Label the original run of W, including both branches, using occurrences in W. Use three sets of original lambda occurrences.

1. Those actually observed as the receiver λh:X in an argument of k. Before any substitutions their bodies have the form h a or (u h) a. The latter has u bound by an earlier lambda.
2. Those observed as the identity in the second form. Originally they were identities.
3. Nonidentity lambdas λu:T.b whose declaration exposes two consecutive products in the open scope and which are actually supplied I(Y) with P(Y) somewhere in the run. Include delivery through aliases.

The first two shape facts follow from freshness of h and of the identity variable, and from the absence of literal identity redexes in W. A surviving receiver with the two applications must already have contained both application nodes around h. A head there can only be a variable supplied by an earlier substitution. Its binder belongs to set 3 by the open typing and actual supply. The sets are disjoint. In particular the first test separates sets 1 and 3. Its proof uses just the two open exposures and the actual identity at a successful child, so applies to all of set 3. The sets are finite subsets of the source labels. We need no decision procedure for them.

We will choose for each original subterm t a term t′ by induction on syntax size, in its original open scope with p added. Require t′ ≡ t and a pair at its ordinary assignment in any R-valid realization of that scope **by the same variable names at convertible declarations**, where p retains its declaration and variables of set 3 have their fully expanded declarations. In particular this works in the full telescope for the third test. No preservation under substitution of arbitrary values for those variables is part of this requirement.

Here are the rules away from one case.

* A variable or sort is unchanged. A product keeps its constructor with a fully expanded domain. Transform the body recursively. If that body is literally k d with k the product's own variable, leave the application visible as k d′. In this case it has assignment convertible to ★. Expose the product of the lookup assignment and join domains to apply, reducing the returned assignment to ★. This gives the required body sorting. In all cases form the product with its domain and body sortings.
* At an ordinary application f a choose an ordinarily sorted product H for the function, from generation. Use (I(H°) f′) a′. The first application has the exact assignment H° by joining domains, and H° has R sort ★. We need a pair at the next return. H° is a literal product since H is. Both fully expanded fields have their uniform sortings. Apply to a′, joining domains again and keeping the codomain. The specialized codomain is R-sorted by the second test with the pair of a′. The additional contraction on the function spine is a head step.
* At an ordinary lambda use a fully expanded domain and the transformed body. This includes set 3. The pair for the body gives an introduction with its sorted actual assignment. At an identity in set 2 keep a literal identity, using the recursively transformed annotation, which has R sort ★. A variable in its body stays a variable.
* At a receiver in set 1 with body (u h) a use the recursively transformed annotation and keep (u h) a′. The declaration T° of u has J with all its old names replaceable. Expose two products before any specialization, as allowed by the open typing of this use and the first test. More explicitly, after exposing the first product using J, the codomain has J in the extension by its parameter. It reaches a second product because application at the fresh h is only a renaming in that field. Expose that product as well. Its codomain has J. This gives the R assignment of the body by domain joins at h and a′, with an R sorting of the return by the J test at those pairs. All older variables are supplied at lookup with their actual sorted declarations. Introduce at this return.
* At a receiver with direct body h a we need a special replacement of the domain X, keeping the body h a′. This is the next test.

The special clauses on applications are overrides **inside** a product or a receiver. The separately chosen version of a subterm taken on its own can use the ordinary application clause. At every argument position actually used by the head computation the operand is still the recursively chosen one, and at an applied lambda only the body spine may bypass an inserted identity. In particular no extra contraction has been inserted around k d, around the supplied function in (u h) a, or around an argument as a whole when it was a variable or literal lambda. The first computation of a retained product never enters its domain.

The ordinary comparisons used in these instructions follow by ordinary context change at the domains and conversion at applications, with ordinary correctness in ★. The R calculations give the assignments in the same conversion classes. No extra product rule is needed outside ★ since we are proving an existence assertion in ★ only.

## Fifth test. An open finite escape at a direct call

The direct use forces X ready in its original scope. It is a proper subterm. It has a **finite escape** in that scope. Choose one path of the open test starting at X and ending at the first mismatch on this path. Ordinary typing supplies all the head evaluations along it. At a wrapped display use the branch giving that finite escape, which can be either one. Do not require escape on both branches. This is an open calculation, with all the enclosing names still variables. On the actual visits to the receiver the supplied instances of X have P.

Every node in this finite calculation comes from a subterm of X with an environment as in the third test. That includes the nodes reached by selecting an identity annotation. All choices in the fourth test for these **original** subterms are available by the smaller-size induction. This does not require an induction on the size of the new terms computed by head steps.

We will construct a literal product Q convertible to X for use as the new annotation of the direct call. Its fields must sort in R, even the codomain after supplying any pair at the domain. We give the precise stronger condition used during the construction. Distinguish the original ambient scope of X from the new variables retained along the open calculation, including variables of exposed products. Keep ambient names at convertible R-valid declarations as in the fourth test. Allow the retained variables to receive **any** pairs at their specialized declarations into any R-valid extension. Require for each returned product:

* It is ordinarily sorted and convertible to the indicated open node.
* After any of these maps its domain has R sort ★, and its codomain has R sort ★ after **any additional pair** for the outer product variable.

These statements imply an R sorting of the product itself by taking the fresh variable at lookup. Uniformity includes weakening into R-valid extensions. The proof is by backward induction on the finite escape.

### Last node

Write the first product at this node as Πr:A.B. Keep A° as domain. After supplying the still missing ambient lambda arguments in any corresponding visit of the original tree this very product has the display, by preservation of head steps under substitution. The new retained names are rigid. There is at least one such visit by the choice of the original direct receiver. For every earlier matched display along the open path, the shape persists and the required child is still among the original choices. At this mismatching node, therefore, the following list is exhaustive.

* B is a whole variable to be supplied. Keep B. Its R assignment reduces to ★. This uses only a lookup or a pair.
* B is Πk:Z.k d with d a whole variable to be supplied. Take Πk:Z°.k d. As in the fourth test ordinary comparison and R assignments give ★ once the domain is sorted.
* B is Πk:Z.k (λg:L.(v g) b) with v a variable to be supplied with an identity. Keep Z° and replace b by b°. The variable v must be an ambient lambda parameter of set 3. Indeed it is free in the open calculation apart from retained names, and none of those can supply an identity. Its own written declaration exposes two consecutive products, by typing this use under the unchanged ambient declarations. Its binder contains X in its body and a use within X, so it is not an identity. It receives a literal identity at a successful child even if v came to this position by several aliases.

For exhaustiveness use the same freshness argument as in the fourth test. A whole variable can supply a product or lambda. In an existing product the k-headed application cannot come from outside. In an existing lambda a direct or already wrapped call would not be a mismatch. Only a variable in the identity position can still change the required shape.

In the third case take the expression for L from the open computation, using the third test. For its replacement take the uniformly R-sorted term reaching the new version by head evaluation. Call it L′. It converts to L. Construct the body as (v g) b° under g:L′. The variable v has its fully expanded declaration, unchanged by maps of the retained variables. The calculation for a supplied head in the fourth test gives the R assignment and R sorting of the return. Use the uniform property of b° with the extra lookup of g. Introduce and apply k, giving a sorting of this B after every required map. We did not try to obtain an R sorting of the **first product of L′**. The role of the continuation is to start a fresh computation there, preserving what the earlier open steps supplied.

### An earlier matched display

Write its first product as Πr:A.Πk:Z.k (λg:L.c), with c = g b or (I(N) g) b. Take the product Q₁ obtained for the chosen child. If it was L put Q₂ = Q₁. If it was N then N ≡ L by ordinary typing. Q₁ might still refer to g. Put

    Q₂ = Q₁[p L°/g] .

In this expression L° is the full expansion of the old L. The special parameter p:Πs:★.s is kept literally at the start even when expanding the rest of a telescope. The argument p L° has a pair at L after any permitted map, by the exact assignment L° and its sorting. Thus Q₂ has the same uniform property by applying the induction with this additional pair. In either case Q₂ ≡ L. Return

    Πr:A°.Πk:Z°.k (λg:Q₂.g b°) .

This is ordinarily convertible to the old product, using contraction of the wrapper when present. For the R proof after any indicated maps, both written product domains have their sortings. Take the additional pair for r and then k at lookup. Sort Q₂ by its property and take g at lookup. The term b° has a pair by full expansion. Use the visible product of Q₂ for g, joining domains and keeping its codomain. Its specialized codomain at b° has R sort ★ by the induction property, including weakening by g. Thus we can introduce and apply k. The returned assignment converts to ★ by ordinary comparison and reduces to ★. This proves the required property.

At the initial direct call use the resulting Q as the written domain, with the body h a′ from the fourth test. The induction on the smaller argument gives a pair for a′ under h:Q at its ordinary type up to conversion. This is an admissible changed scope, since the receiver is not in set 3. Use the property of Q with that pair to provide the exact sorting of the chosen body assignment. This completes the choice of transformed terms and their pair proof.

## Sixth test. Do the selected observations survive?

**Claim.** The transformed W′ has P. The use of the actual tree in choosing the labels does not assume P on any transformed term.

A closure here is an original occurrence together with an environment for its enclosing variables. Its raw value and its translated value are the two expressions of the third test. In the latter, at an occurrence on its own, use the chosen version of the fourth test. Keep the extra name p. A free retained variable has itself for both values. Use closures along every finite branch of the original computation. Open computation in the fifth test followed by the original images gives the same closures at the corresponding positions, allowing extra lookup of an alias. In fact a head step taken while a variable is still free remains that very head step after substitution. Each newly supplied argument is the argument occurrence with its environment composed with the outer images. The same holds on entering a subexpression and retaining its binders. Thus the new versions of these closures are also obtained by composition, using the **translated** outer images. This is an equality about substitution in chosen syntax. It makes no assertion of naturality of the choice of an R proof.

Let Pₙ ask for just n levels with P₀ automatic. Each Pₙ is preserved by arbitrary substitution, by induction using the old head steps and the literal displayed calls. We transfer the tests to the following two kinds of inputs simultaneously.

1. A closure at a node reached in the original computation, beginning with W or a selected annotation, with its translated value. When beginning a direct receiver annotation we may instead use its specially chosen product from the fifth test.
2. A node on the selected finite escape for a direct receiver, with the supplies from a visit in the original run, and the product constructed for this node. Use translated images of the ambient supply, retaining the new names of the open path. In particular at this stage do not remove a name g used by an identity annotation.

Assume the transferred assertions at n for all the indicated inputs. To transfer n+1 in case 1 with the ordinary translation, simulate the finite computation to the first product. At an application the possible extra identity on the function contracts at the head. Its argument is the translated operand. At a lambda with an argument the annotation is discarded and the same environment extended. If the body's application spine was kept visible by a special rule, use its unchanged applications, which merely omit the extra head steps with the same operands. These rules give the same ordinary spine simulation whenever the lambda is consumed. At a variable use the image. Thus at the product the retained body is the one prescribed in the fourth test with the translated images.

Its codomain and displayed argument can be traced through whole variable images to their product and lambda occurrences, respectively. An unevaluated whole argument is always the chosen version of an argument occurrence with images. The displayed k has its literal application. At the receiver label the direct body stays direct. A variable supplied with the identity receives its corresponding literal translated identity. The annotations of the latter and of the receiving lambda are the translated versions at the two child occurrences. Use the induction on n there, taking the special product for a direct child. This transfers the n+1 tests in this case. It is important here that a product's own domain, changed freely in the translation, is never the next position in the test.

For a special product use case 2 at that same depth. At a matched display the new product has the direct shape, retaining the desired child. Use the induction on n at the next product along the escape. When the selected child was an identity annotation, substitute the specified p L° with the translated images for g **after** that induction, using arbitrary substitution preservation of Pₙ. Thus no comparison of the computation of p L° is needed. The discarded branch was also successful in the original tree.

At the last node of the escape there are three cases. At a whole supplied codomain or whole supplied argument use the literal product or receiver description of case 1, transferring the child tests at n. At a supplied v in (v g) b we again have the translated identity since the ambient images correspond. Its annotation takes the ordinary child induction. The other child is L′ with the translated ambient images. By the delivery equation it reaches the translated closure at L by head steps. That closure is precisely the original receiver annotation with the earlier open images composed with the later supplied images, as above. Its label is a variable-head receiver in the original syntax, since this mismatching body with v free cannot have come from a direct h. Hence at that child the ordinary recursive choice for L is the correct one. Use the induction at n and prefix the delivery steps. Prefixing head steps preserves these tests when they lead to the indicated first product. The equation is raw under arbitrary substitution. We have **not** assumed that actual head arguments in later computations come with R assignments.

This proves the induction, including at depth zero. Both the number of original positions used for the syntax induction and the length of each selected open escape were finite. The depth n is unrestricted. The transformed input therefore has P.

### Result of the construction

The following existence statements are equivalent.

1. Some ordinarily sorted input in some pure type system satisfies P.
2. Some ordinarily sorted input in ★ satisfies P.
3. Some input with **R sort ★ in an R-valid context** satisfies P.

Erasure gives 1 ⇒ 2. Use minimality, the preceding construction and the fully expanded ambient context with p added first for 2 ⇒ 3. The root pair gives the R sort by reduction. The reverse implication to 1 uses ordinary soundness. This is an existence result. It does not assert that the original ordinary input has an R sort. In statement 3 the input has to be an application. Its first product has **no R typing in any context** by the head test. Consequently a proof that head evaluation on R-sorted terms always escapes the two-branch test would now suffice to exclude all ordinary inputs.

## Seventh test. A closed loss at one actual identity

There is a closed version of statement 3. Use the [existing R inhabitant](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23) j : Πs:★.s in the [one-sort system](../formal/FrontierResearch/Delay.lean#L22). It supplies exact R images for any R-valid context, as suggested in review. At each declaration A sort its specialization Aσ in the empty context by exact R substitution of the previous images, then use j (Aσ). Exact substitution into the R sorting of the input now closes it, and every Pₙ is preserved by the raw substitution. This also removes p.

**A single redex.** Suppose Y is such a closed term with R sort ★ and P. Put V = Y°, the full expansion, also of R sort ★. Expose its first product

    V ⇝ Πr:A.B .

This exists by conversion with the ready term Y. By J exposure the fields have J. Put a = j A. We have A sorted, a:A a pair and C = B[a/r] sorted, all in R in the empty context. Form

    T = Y → V
    Z = (Y → C) → ★
    F = λu:T.Πr:★.Πk:Z.k (λh:Y.(u h) a)
    G = F I(Y) .

Here r and k do not occur in the displayed receiving lambda. The open applications in F give V and then C by assignment reduction and exact application. The sorted C permits introduction. Thus F:T → ★ in R, including the sorting of T, and I(Y):Y → Y in R.

In **one parallel step** V reduces to Y. Indeed contract the outer identity of each wrapped variable occurrence, erasing the extra declarations in its annotation. The occurrences in the old syntax are disjoint. Reduce the assignment of F from T → ★ to (Y → Y) → ★ using only this step in the *second* field of T. No change to the assigned argument type is required. Hence G:★ in R.

The first head step of G gives a product with the wrapped display and with the **same Y as both children**. It has P and every product reduct lacks any R typing by the trace theorem. In particular G itself has P. Its actual supply is the written I(Y) at this very contraction. Both input types T and Y → Y are R-sorted, and the assigned product (Y → Y) → ★ at which the application is made is R-sorted as well.

Conversely existence of an R-sorted closed application with this single-step display and P gives the original ordinary input. We have proved an existence equivalence. The construction does not give a closed Y independently. It changes the original run in the sixth test by restricting some choices to a successful child, and in the present test by adding a new node. It does not identify all the supplies of that run with any earlier failed universal map.

### What must be lost

This also forces an obstruction in the closed Y. Expose Y ⇝ Πr:D.E. For every raw d and every context, no reduct of E[d/r] has an R typing there, by the same trace argument. Yet Y and its single parallel predecessor V above are R-sorted. Even at the concrete a the return B[a/r] has an R sorting and reduces to E[a/r] by [head factorization](../research/claims/C038.md#1-the-descent-test) from V ↠ Y ⇝ Πr:D.E. The construction forces a loss at a lambda argument in the sense of the original transport question, without requiring a bound on any earlier contexts. It does not claim normality of the terms as in C089.

## Eighth test. Delete an identity applied to a variable

Use exactly Y,V,A,B,a,C,Z from the seventh test. Form a different **closed product**

    M = Πr:★.Πk:Z.k (λh:Y.(I(V) h) a)
    N = Πr:★.Πk:Z.k (λh:Y.h a) .

These give another consequence of the same existence hypothesis, this time for an **internal** contraction.

* M has R sort ★. The identity at V has R assignment V → V. Reduce only its domain to Y using the one parallel step V ⇒ Y. Applying to the bound variable h leaves exactly V as assignment. Expose its first product and supply a as in the seventh test. The body has assignment C with the required R sorting. Introduce, apply k and form.
* N has P, by the assumed P on Y. Thus no reduct of N has any R typing. The one step M → N erases an identity on the bare variable h. Its annotation and the declaration of h are both closed and R-sorted.
* In M the two written children are Y and V. The second child fails the inspection **at its first product**. To see this, all variable uses in the syntax of V have the inserted identity. A literal product retained after head steps must come from a product of the fully expanded source, since a head step at an inserted identity discards its entire domain. Inside such a product, if the inspected inner product exists it too comes from the fully expanded source, possibly by an earlier argument supply. Its own binder k has never been supplied. A use of that k in its body stays wrapped, since substitutions do not contract anything inside the retained product. No earlier substitution can supply this k by freshness. Thus the body cannot be literally k applied to one argument. This proves the mismatch. The first child Y has no finite escape anywhere. In particular M could pass a test using only the receiver annotation. The finite escape here depends on checking the annotation of the identity as well.

Conversely any pair of this form with the R typing of M and the full success of N gives an ordinary input with P by ordinary subject reduction. One cannot replace the required success with mere loss of typability in this converse. The [paired-binder argument](2026-12-14-head-test-limit.md) specifically guards against such an inference from a general loss. The equivalence is for the head test. [C106](../research/claims/C106.md) tests the original EP through a fixed change of declaration with no requirement on head displays.

## Outcome

**Historical EP remains open. Existence of an ordinary input with P also remains open.** If such an input exists, one can require a closed R-sorted one in ★. It can be placed at a single actual identity supply with an R-sorted common input type. One may also force a single identity contraction on a bound variable to turn an R-sorted product into a product sustaining both branches. These are necessary conditions and equivalent existence tests. We have no witness or contradiction. A next question is whether the single deletion can be repaired when the assigned type of the variable comes from the identity's own annotation by erasing only the inserts at variable uses. Even excluding P would leave the unrestricted dependent return problem in arbitrary specifications. The refuted printed rule is separate.

The new arguments are informal. One independent reading covered delivery, its uniform versions and the R typings in the direct-call construction. It contributed the weakening of the ambient hypotheses for delivery and the closing argument using the existing inhabitant. A second reading checked the argument origins, the incompatible roles and the two simultaneous transfers through open escapes. The single-step applications are deductions here, with no new kernel verification.
