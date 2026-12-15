# Products as constructors in an untyped program

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7721678323) · [Problem](../research/problem.md)

**Results.** [A theorem on conversions](#fourth-test-which-ordinary-beta-steps-does-this-validate) lets the binder being substituted occur inside product results, including where an earlier parameter is itself used as a domain. [A second criterion](#seventh-test-binding-the-computed-result-instead) also handles some uses through applications. The general question remains open.

## Plan before investigation

In [the previous interpretation](2026-12-15-reducing-exact-proofs.md#sixth-test-remember-the-argument-passed-through-the-identity), products have to become constants even when a beta computation uses only their positive result fields. Try retaining a product constructor in the code. The aim is a monotone system of equations for predicates supporting **all** eliminations, including arbitrary local contexts and interpretations of earlier actuals. First test the negative input in ΠX:e.Πx:X.e. If leaving it implicit loses the proposed monotonicity, try to separate its earlier input from its actual use. Test whether the interpretation extends to all ordinary conversions and hence gives historical EP. Check [C045](../research/claims/C045.md), [C018](../research/claims/C018.md), [product depth](2026-12-14-product-depth.md) and the [paired binders](2026-12-14-head-test-limit.md). Stop after at most eight unsuccessful tests.

## First test. How a direct domain gives a negative dependence

Take the handling candidates of [the third test in the preceding note](2026-12-15-reducing-exact-proofs.md#third-test-a-response-to-every-p₀-request). This time use **families** P assigning a predicate at every expression T in every R-valid context. Require the candidate laws pointwise, invariance also under conversion of T and persistence on simultaneously weakening the context, T and subject. Thus P(Γ,T,m) implies that m handles T in Γ, and holds for each neutral m handling T there. Neutral means having no lambda reduct. Handling means that every reduct of m has a further reduct R-typed at a reduct of T in Γ. The largest such family ⊤ is handling itself. All families form a set before constructing any codes.

Try to interpret a type by a closed untyped lambda term, its code. The code of an application is an application, and ordinary beta computation in codes is unrestricted. Suppose the code for a product stores a domain **code** and a code for the codomain abstracted over the product input. To test a subject against it, require handling, then take any ordinarily typed argument passing the domain code and require the result to pass the codomain code instantiated with any supplied code for the argument.

For ΠX:e.Πx:X.e the first supplied code can be the very code being tested. This makes the second domain test depend negatively on the interpretation we are trying to define. In particular a syntactic bound on nested products in the written type does not bound this dependency. This is the [C042 phenomenon](../research/claims/C042.md) even at a type with no beta computation. The next test changes what is supplied.

## Second test. Evaluate domains before the application test

Use untyped lambda terms with the following extra syntax. This syntax has ordinary beta reduction, including under the extra constructors, and **no** computation rules for those constructors.

* A constant [F] for any family F.
* A product constructor P(D,x,r.b), with D either a family or a variable for a family. The constructor binds an ordinary code variable x and a separate family variable r in the code b. The latter kind occurs only as a domain label. No untyped lambda binds family variables.

Codes in the semantics have no free variables of either kind. All syntax is finite. Confluence is ordinary lambda confluence with inert constructors. One can erase P to an inert tagged head applied to its label and a double abstraction, using a separate variable for each label variable. The image of reduction from an encoding consists of encodings and each step reflects. Constants and the constructor tag are distinct.

A **permitted input** k is a closed code literally a lambda or a family constant. Its family L(k) is ⊤ in the lambda case and F in the [F] case. Define the family M(c) for **every** closed code c by finite tests. Require handling at the initial subject m and type T. The following further checks concern all finite lists, allowing a weakening to any R-valid extension at each stage.

* If c is convertible to [F], require F at the current subject and assignment. There is no continuation.
* If c is convertible to P(D,x,r.b), take any raw Πx:A.B convertible to the current assignment. Use any argument a ordinarily typed at some type convertible to A and satisfying D at A. Choose any permitted k. Continue with subject m a at B[a/x], with code

      b[k/x,L(k)/r] .

  Here x in the code and the actual product binder are independent variables. At every stop require handling, as at the initial position. In particular a test at a product need not supply even one argument.
* In every other case there is no extra test. Thus M(k) = L(k) for every permitted input.

This is a definition by length of lists, without a bound on the lengths tested. At a product there is **no call to M on the domain**. D has already been given as a family. Different product exposures give the same tests at each finite depth by confluence of codes and stability of their conversion under substitution. The final handling and constant tests persist under weakening. Equivalently one may always allow a weakening before stopping.

The resulting M(c) is a family. Subject and assignment conversion follow by induction on the finite tests, using the same choices and compatibility of subject conversion with application. It persists under weakening by composing extensions. For a neutral subject handling the initial type, each step carries neutrality and handling forward by [C045 §2](../research/claims/C045.md#2-handling-a-reduction), since the domain family implies handling. A constant test also admits this answer. Thus all finite lists pass. In particular a code converting to a product gives exactly the handling condition and the one-argument condition with the indicated M at the result. Arbitrary subsequent lists are already included there.

## Third test. Supplying a computed product

Elimination must allow the code of the written argument d, which may be an arbitrary closed program c. Restricting to permitted inputs would be circular if we had to posit a family summarizing a program **before** defining M. Now M is available.

**Replacement lemma.** If c is convertible to a lambda, take any such lambda k. Otherwise put k = [M(c)]. In either case k is a permitted input with L(k) = M(c). In every closed code context, replacing any number of designated copies of c by k preserves M. This holds also in the presence of product constructors.

Only the second case needs proof. Mark all designated holes by a fresh inert constant u. Run deterministic head reduction until the first untyped lambda, constant or product with a possible pending argument list. The ordinary weak-head factorization property extends to these inert constructors by the same encoding as above, treating arrival at the constructor head with its own two fields as the stop. If an infinite head computation never exposes u then both fillings have that computation. If it exposes u with an extra argument, neither filling can give a constant or product as final answer, since c cannot reduce to a lambda and the extra argument remains. If it exposes u alone, the next family is by definition M(c) with either filling.

Otherwise there is a common head, with the same pending list length. A lambda or an unrelated constant or inert head with extra arguments gives equal tests immediately. At a product with no extra arguments the domain label is unchanged, since u has code sort and is not a family variable. The remaining two bodies are still the same code with marked holes. For each application choose the **same** permitted input k′ and L(k′) on both sides. Substitution commutes with filling the marked holes, as the inputs and fillings are closed. Thus the two tests continue together. Formally, prove equivalence up to any finite list of product observations by induction on its remaining length, stopping with equality of the **full** residual families when u alone is exposed. This last detail matters. Replacing a product by a family constant need not respect the truncation at a fixed list length. It respects the answer over all finite lists. Equivalently transfer any failing finite list while following the common computation. Upon reaching u alone, failure of the residual family gives a finite failing list on the other side, possibly of different length.

In particular the program for a polymorphic input can be used in both positions, as executable code in positive results and by its entire family when it is the next domain. There is no requirement that arbitrary computations have weak head forms.

## Fourth test. Which ordinary beta steps does this validate?

Compute two sets G(t) and J(t) of free variables on each raw expression t. G lists occurrences preventing a pending lambda variable, and J those preventing a pending product variable. Use the usual free variables FV(t), including annotations.

* At variables and sorts take both sets empty. At application take unions for G and J separately. At λx:A.b mark this lambda if x ∈ G(b). For each set take the union of that set at A and that set at b minus x.
* At Q = Πx:A.B mark the product if x ∈ J(B). For a marked product put G(Q) = J(Q) = FV(Q).
* At an unmarked product put

      G(Q) = FV(A) ∪ (G(B) ∖ {x})
      J(Q) = V(A) ∪ (J(B) ∖ {x})

  where V(A) is empty if A is a single variable and FV(A) otherwise.

An allowed beta step contracts an unmarked lambda and preserves the marks of **all enclosing lambdas and products**. Use the equivalence generated by these steps on raw terms. This allows substitution into a result even below a binder that is itself used as a domain, for example

    (λZ:e.ΠX:e.Πx:X.Z) e ↠ ΠX:e.Πx:X.e .

Here ΠX is unmarked because its X is a bare domain in Πx. This is a strictly new permitted step compared with the preceding note. That note sends the function to an inert constant, so its code equality also precludes recovering that conversion via a different allowed path there.

**Theorem.** For any table, an ordinary derivation using only the indicated equivalence at conversion has historical EP. The restriction is on the chosen comparisons, with no restrictions on the reductions to which an answer must be given.

Here is the coding. Assign a closed code to each free variable. Encode a variable by its value and a sort or marked lambda by [⊤]. Use juxtaposition at application and untyped abstraction over the code variable at an unmarked lambda. For Q as above use the following clauses.

1. At an unmarked product use P(D,x,r.b). If A is a pending product variable, use its associated family variable for D. Otherwise use M of the encoding of A. For b encode B with a pending code variable x and a pending family variable r for this binder.
2. At a marked product produce the constant [F] for the following family. Require handling and test against every product convertible to the actual assignment in every further weakening, with the same ordinary argument requirement as in the second test. Test the argument at the family M of the encoding of A. For **every closed code** k test the application by M of the encoding of B with x valued at k. Here x is not pending. This family is available by structural recursion on the source. The family laws hold by the same neutral application, conversion and weakening arguments as in the second test.

The scoping conditions follow from the definitions of G and J. A marked product is free of all pending variables from outside it. At an unmarked product a pending lambda variable cannot occur in its domain, and the presence of a pending product variable in that domain forces the domain to be exactly this variable. Thus M is used only on closed codes. The untyped program of a lambda uses no annotations, even though the tests on free variables are conservative about them.

We detail three coherences.

**Substitution.** Capture-free substitution for free variables leaves marks on old binders unchanged. Indeed for any variable y kept fresh from the inserted terms and not substituted, the membership of y in FV, G and J is unchanged by induction. In the clause for V the distinction between a single variable and a compound term can change at substitution only if the domain was a replaced variable, in which case y is absent on both sides. Apply this fact below each old binder after freshening it. In particular allowed paths persist under arbitrary substitution, extending the substitution to any intermediate free names.

Encoding after syntactic substitution agrees with encoding using as values the codes of the substituted terms. Induct on the syntax in the presence of the pending binders, which are fresh from all substituted terms. At a marked product the two domain families coincide by induction, and for each closed k the two codomain families coincide by induction, giving the same constant. At an unmarked product a pending domain label is unaffected. In every other domain use the induction equality of closed codes. At a pending lambda, closing its variable by any code c gives the encoding with that value assigned. At a pending product, closing the two variables by c and M(c) does so too. In this last assertion the bare-domain clause becomes exactly the family M(c). These closing assertions follow by the same structural induction, as no other call of M or formation of a family constant can depend on a still pending variable. Pending variables of other binders can remain open.

**Conversion.** An allowed root step gives an untyped beta step by substitution and closure at the unmarked lambda. This reasoning also works in an open code with pending variables, provided the redex occurs under binders whose marks persist. In detail, in such a step the argument code can contain pending variables. If the contracted variable occurs in the body, none of its occurrences are in a product domain or in a marked product by the test G. Thus no domain computation or formation of a marked product constant sees the inserted code. Insertion elsewhere merely copies the argument code, avoiding fresh names, with all old marks unchanged. The inserted syntax is evaluated with the same pending variables at each copy. For reduction in a field of a marked product use the induction for both closed family computations, at every code k in the codomain. Convertible codes give equal M. For reduction in an unmarked product domain, if a pending variable is the whole domain no reduction is possible. With no pending occurrences in that domain a reduction cannot introduce any, so its label is unchanged by induction. Steps in an unmarked product body, in an application or under an unmarked lambda use compatibility. A marked lambda stays inert. This proves equality up to code conversion at every allowed edge and hence for all the prescribed conversions.

**Replacement.** For any raw B with an ambient value c for a variable x, replacing c by k from the third test leaves the resulting M unchanged. More precisely the two encodings are identical with designated holes filled by c or k. Induct on B allowing other pending variables. At a domain evaluated by M the induction gives this description of the two closed codes, and the replacement lemma gives the exact same label. At a marked product use this argument in both fields, with each value of the binder held fixed in the codomain. Thus the whole constant is unchanged. At other positions only literal copies of the ambient value can change.

Consequently the unmarked product code has **exactly the same family** as would be obtained by the marked product clause on those fields. In its product test the result code at a permitted k is the encoding of B at k by the closing equation. A test with an arbitrary c now follows by replacement, choosing the permitted k. The reverse direction is restriction. This justifies elimination even when the inserted term computes a product, and even when its code appears both as a domain and in an application.

Finish by the [handling induction and recovery of source validity](2026-12-15-reducing-exact-proofs.md#seventh-test-recovering-the-precise-historical-conclusion). For a D-typed substitution into an R-valid context and an arbitrary assignment of closed codes to the source variables, assume each image belongs to the family of its encoded declaration at its actual specialized declaration. Induction gives the analogous conclusion for the subject at its assignment. At a sort this is handling. At a product or lambda use domain and codomain sorting responses, extending by a neutral variable at a further sorted domain. The product family allows any code at the argument in the lambda test. Conversely at elimination use the code of the supplied term and the substitution equation. The argument admissibility at some type convertible to the domain implies admissibility at the realized domain by ordinary conversion since the latter has an ordinary sorting. At a product test of a lambda, arbitrary convertible products have components convertible to its actual domain and codomain, so family invariance transports these tests. Conversion of the assignment uses code conversion and invariance of the family. The identity substitution in each recovered R-valid context and the restricted correctness of types give the historical conclusion exactly as in the previous note. No functional or normalization hypothesis on the table was used.

## Fifth test. A check with strong normalization

As a check on the boundary of the argument, this fragment still gives strong normalization. Use the [strong-normalization candidates](2026-12-15-reducing-exact-proofs.md#second-test-p₀-cannot-itself-sustain-divergence), this time with no actual types. Constants and labels stand for these candidates. In M require SN at each stop and at a product allow every argument in the label candidate, with arbitrary permitted code. For a constant require its candidate. This gives an SN candidate for each code.

Indeed a clause testing a product takes the intersection over permitted inputs of the arrow candidates from its domain to its next interpretation. To justify this even with infinite unfolding, first truncate by the number of product observations. At zero budget use SN at product heads, retaining the constant tests. At successor budget use the previous budget after each application. An arrow between candidates is a candidate by [the second test](2026-12-15-reducing-exact-proofs.md#second-test-p₀-cannot-itself-sustain-divergence). Intersections preserve the laws. Intersect over all budgets. The full interpretation has the one-step equation, since the domain candidate is fixed and the universal tests commute with intersections. For a marked product in the encoding use the same intersection of arrows for all closed codes at the bound variable.

The replacement lemma transfers a finite failure, using the full candidate when the distinguished hole occurs alone. The three coherences and typing induction therefore work for SN as well, using candidate expansion at a lambda. This check shows why this proof cannot by itself cover a [C018 divergence](../research/claims/C018.md). No bound on the product depth of all ordinary terms can be assumed. In particular the [depth example](2026-12-14-product-depth.md) passes the actual handling test despite its unbounded domain path.

## Sixth test. An application of the earlier parameter changes the question

Suppose we try to keep the constructor P with a more general domain label. Allow the domain to be x d where x is an earlier product variable and d even a single fixed term. At this domain fetch the family of k applied to the encoding of d, with k the permitted input at x. Can these extra domain tests be fixed in advance, independently of M on the exposed product?

Every closed c has a permitted input k = λw.c, with w unused. This k has L(k) = ⊤ regardless of c. Yet k applied to the fixed code of d has exactly the tests M(c). Thus even one application requires interpreting **every** closed code. For example the ordinary type

    Πf:(e → e).Πy:f e.e

uses such a domain. A constant function f = λw:e.T can supply any ordinary T:e there. The code k need not even match f since the code is selected independently of the actual subject. In particular it can return the original product program itself, requiring a negative dependence on the very family to be defined. This is not a contradiction in typing the written type. It blocks the preceding construction of its interpretation by fixed domain labels. The marked product clause still works when used outside any pending variables. Also, as observed in review, in this particular example the rest of the result ignores f. Universal testing of the argument at f e is then equivalent to testing at ⊤ alone. The constant code returning [⊤] realizes that choice, and all the other families are contained in it. Thus the negative occurrence blocks the proposed separate labels but need not be unavoidable after simplifying the whole test.

There is also no repair simply by weakening the comparison on k to just the equality of its own family. Choose constants [⊤] and [⊥], where ⊥ consists of neutrals handling their types. The permitted codes λw.[⊤] and λw.[⊥] both have family ⊤, but application to the same code gives different families. A normally R-typed identity separates them. The replacement lemma used for a head without a lambda reduct is false for this pair.

## Seventh test. Binding the computed result instead

There is a repair for repeated uses of one application. It does not attempt to compute a negative test from the lambda's own family. We give the more general criterion with a right inverse, so that the role of the entire application is explicit.

Use two copies of syntax, one for the ordinary judgment and one for interpreting types. The following is a finite **sufficient condition** on an ordinary derivation. In this test choose ordinary proofs with explicit formation of the literal product at lambda and application, and a separate ordinary proof sorting the final assignment if it is not a literal sort. Require certificates as below for the whole input, including that last sorting when required. A certificate does not need an R derivation.

Decorate the ordinary syntax throughout the rules. A product can have an extra decoration. All usual constructors, including undecorated products, translate recursively into the second copy, retaining all variables and sorts. At a decorated product Πx:A.B supply an expression C with an extra free variable y, an expression U in the ambient scope extended by x, and an expression V in the ambient scope extended by y. These three expressions are in the **second** copy. Use the translation

    (Πx:A.B)° = Πy:A°.C .

Use fresh names and require

    B° and C[U/y]      agree by the fourth test's conversion,
    U[V/x] and y       agree by the same conversion.

The first comparison takes place in the scope of x. Here C contains neither x nor a second hidden parameter. U has no y, and V has no x. These are purely program equations. There is no typing requirement on the second copy. The first copy at this product still has precisely the original dependent codomain B.

The following conventions make the certificate conditions precise.

* In ordinary premises sharing syntax, decorations must match literally up to bound names. Weakening renames both copies together. Substitution in the first copy carries decorations along, substituting the **translation** of the inserted term in their second-copy data. By induction (B[d/x])° is B°[d°/x], including for decorated products. The two certificate equations persist by substitution as in the fourth test. At ordinary conversion require an ordinary conversion of the underlying terms and, separately, allowed conversion of their translations. These paths can differ.
* Use the usual ordinary typing and context rules with the explicit product formation premises above, so introduction uses exactly the decorated B of the body assignment and elimination returns that B with the actual argument substituted. One may repeat subproofs. The extra final proof of sorting must also carry these data with the matching context and target. Using this presentation avoids relying on a new regularity theorem for certificates.

**Claim.** Every such certificate gives historical EP. To see this, in the proof of the fourth test use the family of the translated type at the **original** actual expression. Ordinarily typed substitutions and all handling requirements concern only the original terms. At the decorated product the domain test is the usual one at A°. For each actual argument the result quantifies over all closed codes h for y and uses C at h. This is exactly the test using B° at **all** closed codes k for x.

Indeed one direction chooses h to be the encoding of U at k. For the other choose k to be the encoding of V at h. The two equations, the substitution equation in the second copy and code conversion give these comparisons, including U at that k having code convertible to h. Putting convertible closed codes at a variable gives the same family by structural induction as for replacement, with code conversion in place of replacing holes. No actual argument changes in this calculation. Thus the introduction and elimination arguments of the fourth test apply to all products in the first copy. The converted type at an ordinary conversion uses the given second-copy comparison. Recovery of R validity, assignment below the original target and the optional exact last sorting are as before. This proves the claim.

For the simplest repair, let every use of a variable f in a translated codomain start with the very same f e. Take U = f e and obtain C by replacing these prefixes with y, with the same replacement at all copies. Take V = λw:e.y. The first equation is literal and the second contracts an unused binder. More generally U can start with f and have any fixed nonempty list of arguments in scope, even mentioning f. A constant function with that many binders gives the right inverse when C has the required factorization. The prefixes can be used as functions again in C.

For example, in ★:★ use

    (λZ:e.Πf:(e → e).Πu:f e.Z) e  ↠  Πf:(e → e).Πu:f e.e .

In the fourth test the product binding f is marked and the displayed lambda is marked too. With the indicated decoration at that product the translated step is

    (λZ:e.Πy:(e → e).Πu:y.Z) e  ↠  Πy:(e → e).Πu:y.e .

It is allowed. The second copy deliberately does not type y as a sort in this program. Ordinary formation is at the original f e, on both sides. To exhibit an actual use, declare a variable at the left-hand type and convert its assignment to the right-hand product. Both sortings use only the common rules and can carry the displayed decorations. The ordinary example is easy for R. It checks the difference between the two sufficient tests.

## Eighth test. Several different uses of one input

The right-inverse argument works with a finite list of expressions U₁,…,Uₙ for one input x, with a single simultaneous right inverse V(y₁,…,yₙ). Require n positive. Replace the equations by

    B° ≃ C[U₁/y₁,…,Uₙ/yₙ]       and       Uᵢ[V/x] ≃ yᵢ for all i,

where ≃ denotes the permitted conversions in the second copy. Here C is in the ambient scope extended by all yᵢ and the Uᵢ are in the ambient scope extended by x.

For precision, extend the product constructor **in the second copy only** to bind this many variables simultaneously over one domain. In the definitions of marks check each of its variables in J of the body and mark the product if any check succeeds. Remove all the bound variables in computing the sets. The domain is outside their scope. The program P has one domain label and n bound pairs. At a product test take exactly **one actual argument**, but choose n permitted inputs separately and substitute them and their labels in the body together. At a marked product use all n-tuples of closed codes. These changes retain the proofs above. The finite-list definition still proceeds by one actual application. At replacement use the identical permitted tuple for the continuation. Close one code variable and its label at a time using fresh names, then apply the replacement lemma successively in each coordinate to pass to arbitrary tuples. The conversion and substitution inductions remove a finite set of fresh names in place of one. At the decorated product choose the tuple of Uᵢ values at k in one direction and the single V value at the tuple in the other. Each coordinate comparison follows by its own equation. Thus the two tests again agree. The first copy has no extra product rule.

In ★:★ put A = e → e → e and take

    t = λa:e.λb:e.a      s = λa:e.λb:e.b
    Πf:(A → e).Πu:f t.Πv:f s.Z .

For Z:e take U₁ = f t, U₂ = f s, V = λg:A.g y₁ y₂. The two comparison paths are contractions of unmarked lambdas. The two-variable version of C is Πu:y₁.Πv:y₂.Z. Thus an enclosing lambda binding Z can again compute the result. In particular this test handles distinct inputs even with arbitrarily many repetitions of the two uses in the corresponding domains.

**Limit of the simultaneous inverse.** For f:e → e, take U₁ = f e and U₂ = f (e → e), using literal translations of both inputs. The two applications have sort e. No V works for these programs, even if arbitrary raw beta conversion is allowed in the two equations. Otherwise V e would convert to y₁ and V (e → e) to y₂. Run weak-head evaluation on V a for a fresh a. A step remains a step under either substitution. An infinite computation therefore precludes either required answer. If computation stops at a head other than a, both fillings keep that head. If it stops at a with any pending list, neither filling can give a variable head since both fillings are inert. This uses weak-head standardization at the two variables. The same reasoning holds for the extra inert product constructors. This refutes the proposal to give **every** list of ordinary applications independent program variables by those equations. It does not refute historical EP or even all certificates for a term containing this pair.

## Outcome

**Historical EP remains open.** These proofs are informal. Separate independent readings checked the replacement and scope arguments and the right-inverse criterion through the seventh test. The finite-tuple extension and the last two-input obstruction are ordinary arguments here. The previous distinction from the refuted printed rule is unchanged.

The certificates still imply strong normalization by the fifth test. For one actual argument the intersections of arrow candidates over the original and transformed program choices agree by the same two choices of codes. Consequently they do not settle the dependent-domain transport problem in the presence of [C018](../research/claims/C018.md) computations. The [paired-binder control](2026-12-14-head-test-limit.md) still precludes restricting every failure to a particular display.

This stops the approach by independent input variables. The last obstruction concerns separating code values. A different question is whether for handling one can quantify over the possible **uses** of a parameter jointly, instead of reconstructing each tuple of results with a right inverse. This needs a property of actual R replies that does not also force normalization.
