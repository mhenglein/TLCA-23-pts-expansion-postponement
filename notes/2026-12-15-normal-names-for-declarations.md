# Can a normal variable application stand for a declaration?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7726544342) · [Problem](../research/problem.md)

**Result.** Under [Six](../research/claims/C103.md), normal judgments recover in arbitrary-length R-valid contexts whose declarations arise by [successive weak-head product exposures](#sixth-test-an-arbitrary-sequence-of-product-exposures) from applications of normal terms. This includes some declarations with no normal form. The endpoint criterion is equivalent to Six. [A closed positive control](#eighth-test-independence-alone-does-not-suffice) defeats the stronger proposal to give every declaration such a representation. Historical EP remains open.

## Plan before investigation

The [fixed declaration comparison](2026-12-15-before-the-return-product.md#eighth-test-one-fixed-declaration-and-no-assumption-of-six) reduces a closed specialization failure to using g:ΠF:G.F i with a normal argument. Can a similar variable call stand in for **each** variable in an arbitrary R-valid target telescope? Try reflecting a proof by inverting the calls to fresh variables, without requiring actual witnesses for their entire polymorphic types. Compare the fixed [five-node test](../research/claims/C068.md), its [normal source](../research/claims/C089.md), [C103](../research/claims/C103.md), [C107](../research/claims/C107.md) and the [unique return](../research/claims/C115.md). Check contractions under the telescope, between uses of the same variable, and at a body receiving a genuine lambda. Distinguish reflection at a specific call from recovering a sorted reduct of its return. Pivot within eight unsuccessful tests.

## First test. Invert whole names

Use any PTS. Take R-valid Γ,Δ. In Δ choose distinct special variables hᵢ with fixed lists qᵢ of **normal** operands over Δ, and write nᵢ = hᵢ qᵢ. A list may be empty. Regard these saturated occurrences as indivisible names. Ordinary expressions for this proof are generated from these names, nonspecial variables, sorts and all constructors. Binders introduce ordinary variables. Thus hᵢ qᵢ a means applying the name to a, even if that application has further operands. The parsing is unique since the head identifies the required prefix length and operands. There is no restriction on Δ's declarations, or on the use of special variables inside the fixed operands.

Define π by replacing each name by a chosen term cᵢ in Γ. Replace each nonspecial free variable y of Δ by an arbitrary term dᵧ in Γ, and act structurally elsewhere. Lift under binders, keeping the fresh variables. Neither the cᵢ nor the dᵧ need be normal. Assume

* each declaration Y of a nonspecial variable y, weakened to Δ, is in the grammar, and Γ ⊢R dᵧ:πY,
* for every R assignment V to nᵢ in Δ, V is in the grammar and Γ ⊢R cᵢ:πV.

There is **no** required image of an unsaturated special variable with a nonempty list. Then for any R typing of a subject t in the grammar in Δ, its assignment T is in the grammar and

    Γ ⊢R πt : πT .

This also holds under an additional local telescope in the grammar with its translated declarations, assuming both extensions R-valid.

**Proof.** The grammar is closed under reduction. A name is neutral and normal, so no redex enters its interior or uses its head as a lambda. At any other redex use closure under substitution for local variables. The replacement π takes reductions to reductions by the same substitution law. New redexes after replacement are immaterial. This is related to the [inert-image argument](../research/claims/C077.md#a-substitution-lemma) but we use only the forward implication on the parsed expressions.

A typing of a fixed name in a longer context is obtained at an assignment weakened from Δ, by [R strengthening on the subject](../formal/FrontierResearch/Thin.lean#L72-L131). To see agreement of the assignment too, at the last binder compare the identity renaming and the map lowering the indices by one (with predecessor of zero zero) and then shifting back. They agree on the weakened subject and on the declarations of all older variables. The agreement assertion of the same induction makes them agree on its assignment. Thus dropping the last variable and weakening the resulting assignment returns the very one asked for. Iterate over the suffix. The hypothesis therefore covers it. For a precise induction one can use the equivalent rules with validity required at the root, lookup at any declared variable and no explicit weakening. Transform ordinary R proofs by induction under declaration-preserving weakenings. Conversely in a valid context the premise of a product or of an abstraction needed to justify extension is available from its domain sorting, extracted from formation in the latter case. One may expose that formation after stripping assignment reductions. This gives back ordinary R proofs.

Induct on such a proof stopping at whole names. Lookup elsewhere uses the given proof or the added declaration. At assignment reduction use closure and preservation of reduction. At application the function assignment is a product. It parses structurally, so we have translations of both fields, the required exact argument assignment and the substitution equation at the return. Formation transports both literal sorts, extending after the first premise. At abstraction first inspect its formation proof, obtaining the domain sorting and hence a valid translated extension. The body proof gives an assignment in the grammar. The entire introduction product is therefore in the grammar too, so its original sorting proof transports by induction. Introduce. This proves the assertion. It applies also to any reduct of a subject in the grammar **given an R typing of that reduct**.

**Checking the name premise.** It suffices that a type Vᵢ in the grammar bound all assignments of nᵢ from above by reduction, and that cᵢ have R assignment πVᵢ. Such a bound is obtained by starting from the declaration of hᵢ and for every operand weak-head evaluating to the first product, then taking the codomain at that operand. This calculation needs only raw exposures. Invert each application and use [head factorization](../formal/FrontierResearch/TwinStream.lean). Thus it is fine for a special variable to have a large, even uninhabited, product type in Δ.

## Second test. Arbitrarily many declarations

Assume [Six](../research/claims/C103.md) in a table with e:e and (s,e,e),(e,s,e) for each s. Fix an R-valid Γ. For each xᵢ:Aᵢ in Γ choose a name nᵢ in a normal R-valid Δ as above, with a distinct head. Write σ for the map xᵢ ↦ nᵢ. Suppose

1. The names have ordinary typings in Δ at the successive Aᵢσ.
2. Every assignment of nᵢ in Δ reduces from Aᵢσ, possibly via a common intermediate bound as above. In symbols Aᵢσ ↠ V for each such assignment V.

Use no nonspecial variables, or supply exact images for them as in the first test. Take cᵢ = xᵢ. Since π(tσ) = t, these hypotheses imply the name premises by assignment reduction. Any *normal* subject m with Γ ⊢D m:T and Γ ⊢D T:s has an R assignment U ≡ T with an R sorting of U in Γ.

Indeed σ takes the ordinary judgment into Δ, preserving normality of the subject because the names are normal and neutral. C103 gives the two R proofs there, at some V ≡ Tσ. The first test makes V translatable and gives both conclusions at U = πV. Join V and Tσ. The join is in the grammar and π preserves the two reductions, giving the comparison. The same proof gives the exact R assignment when T is normal, by ordinary substitution followed by C103 condition 4 and the first test. An ordinary sorting of T is then unnecessary.

Consequently these names suffice for the unchanged [five- and seven-node subjects](../research/claims/C089.md#tests), for target telescopes of arbitrary length. At Five use ordinary type correctness, or condition 4 for a bare sort. At Seven use the transported ordinary sorting. No name for an additional dummy binder is needed. These conclusions concern the target telescope. They do not depend on whether a particular original supply to it already has exact assignments.

## Third test. Open normal inputs to a head computation

We now construct names. Keep the mixed rules from the second test. We do **not** assume Six until applying the second test. Fix an ordinary telescope Δ where the actual expressions will live. Use a generic telescope Z with a map q into Δ, consisting of normal terms having their required types in **ordinary** typing after preceding images. These actuals may be open. We need no R proofs of the q's. Use N for proofs by the common rules with normal subjects and assignments throughout, including normal generic declarations with N sortings. Require separately the N sorting of a generic assignment whenever needed, as [normality alone does not supply it](2026-12-15-before-the-return-product.md#why-require-the-extra-sorting).

We give the details of the compilation in this setting. An ordinary judgment in Δ can be represented by a generic normal term with its assignment, extending Z, with both reducing to the original after q. Use normal local suffixes mapping to the ordinary local variables at convertible declarations if only comparison is needed on assignments. At literal sort assignments keep the literal. For the variables of Δ, start Z with representatives as follows. Begin with p:H mapped to i, the polymorphic identity H = ΠA:e.A → A, i = λA:e.λx:A.x. In order, represent the ordinary sorting of each declaration over the preceding variables, then extend Z by a variable at this represented type mapped to the actual variable. The declarations comparing by reduction suffice. They need not have normal forms after interpretation.

This is the [C088 induction](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments) with its projections admitted on easier premises. For local suffix Λ and normal m:X to be changed to normal Y, use N sortings for X,Y and require X(q) ≡ Y(q). Add a parameter at

    (ΠZ.ΠΛ.e → X) → ΠΛ.e → Y

before Λ, with actual λF:(ΠZ.ΠΛ.e → X).F q, using the previous Z,q only. Mixed formation gives the N sorting. The actual is normal because all its arguments are. In Δ it has the required ordinary type, by forming the indicated product after q and using ordinary conversion. Applied generically to λZ.λΛ.λ_:e.m and then the local variables and e, the parameter gives a normal neutral of type Y which reaches m(q) after interpretation. New Z entries do not change the preceding expressions or their interpretations.

In the enriched ordinary induction use the variables just given. For a product represent its fields at their literal sorts. For introduction represent both fields of its ordinary product, changing the body to the represented codomain. At application do the same with the product fields and change **both** operands to their represented types by the given operation. The argument becomes neutral, so the assigned instance and its separate sorting are obtained by normal neutral substitution. Conversion changes the type by the operation after representing its sorting. Enforce a literal assignment at the end when necessary. At every step requiring a change the source has an N-sorted assignment unless that assignment is a literal sort without axiom. In that case it cannot convert to any ordinarily sorted type by ordinary reduction and generation. Thus no such change is required. These are the same cases as in C088, with common rules sufficient in the generic derivation. In the initial version the assignment reduces to the original. In the version with changed local declarations only the comparison is required, using the original representatives under ordinary context change.

We need **a different application operation** that runs at the head without touching either operand. We shall use it only when the two chosen types of the function have N sort e. For D,T of N sort e with D(q) ≡ T(q), add a parameter at

    (ΠZ.D → D) → D → T

with actual λF:(ΠZ.D → D).F q as before. We are outside any local suffix. Applying it to λZ.λx:D.x gives J:D → T, and

    (J f)(q) ⇝ f(q)

for any payload, by head steps. In particular for already given normal f:S and a:U with N sortings S:e and U:e, let S(q) convert to an ordinarily sorted Πx:U(q).B with B:e under x:U(q). Represent B at e with that additional local variable, obtaining B₀. Take

    T = Πx:U.B₀[p U x/x]       and use       (J f) a .

The resulting term is normal with N assignment B₀[p U a/x], N-sorted at e by normal neutral substitution. Its assignment after q compares with B[a(q)/x]. Its interpretation reaches f(q) applied to **exactly** a(q) by head steps. The term a itself may be a lambda. No requirement that an arbitrary input to an original function have type of sort e has been made. The restriction is on applications made by the compilation.

## Fourth test. Deliver an arbitrary application tree literally

Call a term an application tree if it is normal or an application of two application trees. Equivalently it has no beta redex strictly below a lambda or product, counting both fields. There is no restriction on applications above the normal parts. Write

    K(A,d) = ΠP:(A → e).(Πx:A.P x) → P d .

For Δ ⊢D d:A with A ordinarily sorted, a delivery of d at A means a generic term c as in the third test with an N assignment of N sort e interpreting to K(A,d) up to conversion, with

    c(q) P k ⇝ k d

for any raw P,k, stopping at that application. This is [the earlier delivery equation](2026-12-15-before-the-return-product.md#discharge-a-finite-block-at-the-head), now in possibly many sorts. If A has sort s, both A → e and Πx:A.P x form at e by (s,e,e). The entire K forms at e. No axiom for s is required.

**Using a delivery.** Given a normal generic f with N assignment of N sort e interpreting to Πx:A.B up to conversion, where A has an ordinary sorting and B has ordinary sort e under x:A, build an expression reaching f(q) d at the head. Represent λx:A.B in the third test and change by its first operation to a represented arrow A₀ → e of N sort e, with A₀ representing A. This is possible because the ordinary assignment is A → e of sort e. Denote the result by M. Build c M f with the head operation twice. The first application uses the predicate domain A → e after ordinary comparison. The next uses the domain Πx:A.M(q) x, convertible to Πx:A.B. Both these domains have sort e. The result has an N assignment of N sort e interpreting to M(q) d ≡ B[d/x]. The head equation follows by erasing the two operators and using the delivery. In this calculation there is no evaluation of M(q).

**Theorem.** Every ordinarily typed application tree at an ordinarily sorted assignment has such a delivery, with normal actuals in Δ.

For a normal leaf d:A, represent A at its literal sort to get A₀. Add a generic v:A₀ supplied by the literal d in ordinary typing. Use

    λP:(A₀ → e).λk:(Πx:A₀.P x). k v .

The whole term and assignment K(A₀,v) and the latter's sorting have N proofs. The head equation is literal. In particular there is no need for a generic typing of the syntax of the leaf itself.

For an application f a take by ordinary generation the product Πx:A.B, with A:s and B:t in the appropriate scopes and a formation rule (s,t,u). Generate deliveries for f at that product and a at A by induction, weakening all earlier syntax as needed. Represent A and B at their literal sorts, with the latter under the additional variable, obtaining A₀,B₀. Put L = Πx:A₀.B₀. Use the generic function

    λg:L.λy:A₀. λP:(B₀[y/x] → e).λk:(Πz:B₀[y/x].P z). k (g y) .

This has an N assignment ending in K(B₀[y/x],g y) with its N sorting. In particular the use of g at a **variable** leaves its assignment normal, and the two outside products use (s,e,e) and (u,e,e). Use the preceding delivery operation first with f, then a. All required intermediate return types have sort e. The final expression delivers the **literal** application f a. In the head calculation, the outer delivery puts a on the stack, the first delivery puts f ahead of it, and the generic function passes f a as a single operand to k. It does not enter f, even if f is a lambda. The interpreted assignment compares with the required K by ordinary generation. Conversion of the input assignment only changes this comparison. This finishes the structural induction.

### A sort with no axiom

If a type T in Δ has ordinary sort s and is an application, then s has an axiom. Indeed an ordinary application result admits an ordinary sorting by product formation inversion and substitution. Every allowed conversion of the result to a new type includes a sorting of that type. In particular any literal sort convertible to the initial result is sorted by ordinary subject reduction and generation. Thus for a **nonnormal** application tree T:s the theorem applies at A = s. A normal T can be used directly below, even if s has no axiom.

## Fifth test. A class strictly beyond declarations with normal forms

**Theorem.** In any of the mixed tables, under Six the normal-subject conclusions of the second test hold in every R-valid Γ where each declaration **has an application tree as some reduct** in its own open prefix. In particular a failure of historical EP in ★ or Ω⁺ while Six holds requires, at every failed C089 Five or Seven, at least one declaration whose **every reduct** has some redex under a binder.

Build Δ in variable order. Suppose the earlier variables have names as in the second test. For the next declaration x:A take a reduct X of A which is an application tree. Then Xσ is an application tree in the current Δ by substitution of normal neutral names. It has an ordinary sort s by ordinary subject reduction and the ordinary map supplied by earlier names.

If Xσ is normal, add h:Xσ to Δ and use h for x. The declaration has its R sorting by C103 in this normal prefix. If Xσ is nonnormal, put T = Xσ. By the fourth test it has a delivery c at s. Let s have axiom s:p₀. To the delivery apply the **use** operation with the generic function

    λv:s.Πr:e.v .

Indeed Πr:e.v forms at e by (e,s,e), and the function has type Πv:s.e of sort e by (p₀,e,e). Its normal generic result E has an N assignment of N sort e, interpreting to e up to conversion. Give E the literal assignment e by the change of type in the third test if needed. That change reaches the old E(q) at the head. Thus the resulting normal expression satisfies

    Z ⊢ E:e      E(q) ⇝ Πr:e.T

with the exact T in the first product and r unused. All actuals q are normal in Δ and meet their successive declarations in ordinary typing. Add a fresh h:ΠZ.E with its R sorting and put

    n = h q e .

This declaration is closed and normal. In ordinary typing the successive applications allow the indicated assignment T and hence Aσ by conversion. Every R assignment of n reduces from T by variable inversion and head factorization. The terms satisfy exactly the two requirements of the second test since Aσ ↠ T. Earlier upper bounds still hold by weakening and strengthening. Repeat and apply that test.

For normal Xσ we could also use h:Πr:e.Xσ and n = h e. Nothing depends on an inhabited interpretation of h, or on all the actuals from different stages being simultaneously closed.

### Comparison with the normal form condition

The hypothesis is stable when a declaration is replaced by an ancestor. It also includes arbitrary applications of normal terms even when there is no normal form. A control in ★ will be given below. The proof did not invoke any upper bound on the number of declarations, the lengths of head computations or the number of normal leaves. In particular we have not replaced an unbounded telescope by checking all telescopes up to some size.

## Sixth test. An arbitrary sequence of product exposures

Work as before. Here is a strictly wider hypothesis for the second test. At each declaration x:A, work over its preceding prefix. Start with **any** ordinarily sorted T₀ having some application tree as a reduct. Choose a finite sequence

    Tⱼ ⇝ Πz:Dⱼ.Bⱼ         Tⱼ₊₁ = Bⱼ[aⱼ/z] .

Use the first product at every step. Require an ordinary typing of each aⱼ at Dⱼ and that aⱼ have a normal form. If the last term Tₙ is a **reduct of A**, this suffices. An empty sequence is permitted. There is no requirement that T₀ be related to A except through this sequence. All sorts are allowed.

First take an application tree reduct of T₀ and replace the arguments by their normal forms. The resulting sequence is still defined, with every term a reduct of the former one. At each product use confluence to obtain a product reduct of the changed term, then head factorization to see that the new first product is below the original one. Ordinary subject reduction sorts it. The argument at its old type can be given the new domain by ordinary conversion. Apply substitution and continue. Next perform σ using the earlier names. The same head paths and endpoints are obtained after substitution. The chosen initial tree remains an application tree and all the arguments remain normal.

Use the fifth test construction with this initial tree to obtain a fresh normal variable application with the tree as its assignment bound. Continue the **same spine** with the chosen normal arguments after σ. The resulting normal name has the required ordinary typing. Its upper bound by the first test is the last changed term after substitution, below Aσ. There is no use of R subject reduction. The context construction therefore works whenever **each** declaration has such a sequence.

The same proof applies to one more ordinary sequence in the final prefix, even in the absence of any original declaration at its endpoint. Form the fresh name as before. It has an ordinarily sorted assignment since the last term is ordinarily sorted. Under Six the name has an R-sorted assignment by C103, reducing from the last changed term after substitution. The latter term uses only earlier names. By grammar closure and the first test the sorting reflects to Γ. To justify dropping the newest head variable when applying the first test, strengthen the sorting on its subject, a reduct of the upper bound and hence independent of that head. We obtain a sorted reduct of the original endpoint. Thus **every such sequence has a sorted reduct of its endpoint** in every prefix covered by the criterion.

For instance, if an ordinarily sorted application tree in such a prefix exposes Πr:e.B then B[e/r] has an R-sorted reduct. This is the direction required by [C107](../research/claims/C107.md) at its actual first product, without a delayed comparison. The initial term need only reduce to an application tree. This includes a tree of applications whose leaves have normal forms, by normalizing the finitely many leaves separately.

**Exact strength.** The endpoint conclusion already implies Six in the empty context for a single step at e with unused binder. For a closed specialization test from C103 use (λZ.Πr:e.E) q with r fresh. This tree has R sort e by domain joins and its first return is exactly E(q). Likewise C107 with the restriction that p r has an application tree reduct is equivalent to Six. It includes the normal predicates of the C107 equivalence, and the forward implication just proved gives its conclusion.

### Two separations

Use the [unconditional representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) in ★ to write an application tree L of closed R sort ★ having the [C018](../research/claims/C018.md) stage T₀ as reduct. Namely take (λZ.E) q from that representation, using the domain joins of C088 to obtain the literal sort. The indexed stages have no normal form. Otherwise the first frame reached from such a stage must reduce to its normal form by confluence. The identity survives as an argument of the rigid product variable, so the next stage has a normal form properly inside the first. An infinite descent in size is impossible. Thus L has no normal form either. This witnesses strictness of the fifth test over declarations with normal forms.

Now A = Πx:★.L is a closed R-sorted declaration type with **no** application tree reduct. Its codomain would have to be a normal reduct of L. But the sixth test uses

    T₀* = (λZ.Πr:★.Πx:★.E) q .

This is an application tree with first product Πr:★.Πx:★.E(q). After supplying ★ the result is exactly Πx:★.E(q), a reduct of A. Thus the sixth test permits every reduct to have an internal redex.

## Seventh test. Two simultaneous restrictions

Use the [independence invariant of Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/7649cb31f8c915816ed749ef9c59179f6fcdda86/notes/route-a-trace.md#first-try-to-break-the-argument). At every redex require the function lambda to mention no binder enclosing the redex. Add this second syntactic test, inspecting both lambdas and products throughout the term.

> Whenever the variable of a binder is applied to any argument anywhere in its scope, the binder's annotation is **literally a product**.

A normal ordinarily typed term passes both. The second test follows by generation at the occurrence of the bound variable, subject reduction of its ordinary declaration typing, and confluence with a product. Normality forces a literal product. Both properties survive forming applications at top level and substituting terms passing the tests for free variables, by capture avoidance. In the second test, no free occurrence of a variable supplied from outside a retained binder can become that binder's applied variable. In independence, a new redex from such a substitution has a whole supplied lambda as operator. It is independent of the intervening binders. An old operator having no such references cannot gain them either.

Consequently both properties survive weak-head steps and passage from a product to the codomain applied to a passing input. Thus every sequence in the sixth test has an endpoint with a reduct passing **both at once**, by first reducing the initial pieces and operands as there. The assertion also applies when the initial tree is assembled from normal terms in an open context. The tests impose no restrictions on free variables of those terms.

### A restriction on all exact assignment bounds under Six

In fact, under Six any successful naming as in the second test forces each original Aᵢ to have a reduct passing both. This applies even if the terms and Δ were obtained in a completely different way.

Start with the normal declaration of the head of nᵢ and follow its actual normal operands, always taking the first product and instantiating its codomain at the operand. Each product exists by ordinary typing and generation. By product injectivity the required domains are ordinarily sorted and the corresponding operands have those ordinary types, using ordinary conversion. These assertions can be proved by induction on the application spine, retaining the ordinary assignment at the current computed return up to conversion. The head has only its declaration in ordinary typing up to conversion. The result V obeys both syntactic tests.

Moreover V is an actual R assignment of nᵢ. By Six and [C103 condition 5](../research/claims/C103.md#the-equivalences), each normal operand has an R assignment convertible to the required domain. In fact the existence of **any R typing of the whole name** suffices in place of Six for this argument. Invert the typing of its successive applications. At each stage the product used reduces from the first product at that stage by the prefix bound and head factorization. Thus each operand already has an R assignment reducing from the computed domain. At the head take its declaration, and at each application reduce the assignment to the first product. Join just the domain with the operand assignment, keeping the codomain unchanged. Thus the second test requires Aᵢσ ↠ V. By [inert pullback](../research/claims/C077.md#a-substitution-lemma) some reduct A′ of Aᵢ has A′σ = V. Both tests reflect to A′. An offending redex and its offending reference would survive the substitution. A use of a bound variable would also survive, and a nonproduct annotation could not become a literal product by substitution of neutral names.

This proof requires the assignment bound before π. The first test itself is more general. In particular it permits auxiliary variables interpreted by terms that can create new redexes.

## Eighth test. Independence alone does not suffice

Here is a closed R-sorted type in ★ that is independent but has **no reduct passing both tests**. We use the [paired-binder grammar](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/7649cb31f8c915816ed749ef9c59179f6fcdda86/notes/route-a-trace.md#mark-a-whole-judgment) just for preservation of nonnormalization and dependence, with the unique sort. The point is to delay that dependence until the demanded product is exposed.

Take H,i and G = H → ★ as in the [fixed call](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation), and a closed normal f:G such that f i has the C018 stage as a reduct. The construction is λp:H.p L b q with b: L the abstraction over the parameters in the unconditional representation of that stage. Thus f and i have these R assignments and f i has no normal form by the fifth and sixth tests.

In the scope w:★,t:w write a bar for the paired translation. Each product and lambda is followed by an unused binder of domain w, and each application is followed by one more argument t. Formation in ★ and exact application prove preservation of R typing by induction, since a contraction translates to two contractions. The bar preserves normality. Put

    U = bar(G)        V = bar(H)        F = bar(f)       a = bar(i)
    D = F a t = bar(f i) .

D has R sort ★. Every reduct of D contains a redex whose function mentions w. Indeed it has the paired grammar of the linked argument. One principal contraction leaves a dummy lambda until application at t removes it. All lambdas either bind the dummy or have its binder immediately inside. A normal reduct would erase to a normal reduct of f i by the same grammar, which is impossible.

For each pair (B,b) = (U,F) or (V,a) the following **closed normal** term has the indicated R type, using fresh names for its copies of w,t:

    J_b = λw:★.λt:w.λk:(B → ★). k b
        : Πw:★.Πt:w.(B → ★) → ★ .

Now in the original scope w,t define

    N = J_F w t (λg:U. J_a w t (λv:V. g v t))
    M = J_F w t (λg:U. J_a w t (λv:V. Πx:g v t.★)) .

Both have R sort ★, since the marked G gives g v t : ★. Head steps take N to D and M to its **first product** Πx:D.★. In N stop as soon as D has been delivered, even if it too can take steps.

The required type is

    A = Πw:★.Πt:w.Πb:N.Πz:M. z b .

For its R sorting reduce the assignment of z to Πx:D.★ and that of b to D. This uses no subject reduction. In A the only redex operators are the closed J terms. In particular there is no redex in the normal F or a used inside them. Yet at any reduct passing the second test the annotation of z must be a literal product, since z b persists. By head factorization this product reduces from Πx:D.★. Its domain therefore has a redex whose function mentions the enclosing w. This violates independence in that same reduct.

Hence even for a single declaration x:A there is no sequence of the sixth test reaching a reduct of A. Under Six there is no family of names meeting the second test either. The example has an R sorting and supplies no failure. It separates a condition on redexes alone from what is forced by the **ordinary typing of the normal pieces**.

## What remains

**Six and historical EP remain open.** The endpoint theorem goes beyond normal and weakly normalizing declarations without obtaining all R-valid contexts. It leaves intact the [paired-binder warning](2026-12-14-head-test-limit.md). The [printed rule](../research/claims/C001.md) is refuted.

The obstruction in the eighth test is in the domain M. In ordinary typing we could use Πx:N.★ instead, since both reduce to Πx:D.★. This would make the head product visible immediately. In R that replacement cannot be justified by ordinary context change. Does a proof at the visible domain transfer back when application of the head returns the very same codomain, and can one answer the intervening requests for a sorting of the **whole** product? The exact reduction bound in the second test seems too restrictive for that purpose.

These are informal arguments. Independent review checked tests 1–5 and 6–8, including the mixed rules, the sort with no axiom and the distinction between a name and a free variable. The agreement step in strengthening, exact strength at C107 and the weaker existence premise for the syntactic obstruction were made explicit following review. No new formal result is claimed.
