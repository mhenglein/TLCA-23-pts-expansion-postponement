# Before the last projection

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7750861220) · [Historical problem](../research/problem.md)

**Results.** [One comparison at each projection](#at-a-projection) suffices for S, even using different pre-existing valuations. At two parameters [pointwise equality can be impossible](#fifth-test-an-obstruction-already-at-two-projections) while matching ranges works. For [another class](#seventh-test-compare-chosen-products-by-their-raw-conversion-class), a failure would imply an [odd cycle through actual domains](#eighth-test-one-negative-equation-forces-an-ordinary-cycle-if-it-fails). The full problem stays open.

## Plan

Try to discharge the [last projection](2026-12-15-recovery-under-further-contractions.md#eighth-test-return-to-closed-normal-syntax) in the equivalent S test. Start with the monomorphic identity. Test a second projection whose two return types agree only after an actual beta computation in a product domain. Compare the [row calculation](2026-12-15-reducing-exact-proofs.md#fourth-test-a-finite-check-on-the-projections), [product programs](2026-12-15-products-as-programs.md) and [normal representation](../research/claims/C088.md). Can one match the computed returns while still permitting arbitrary interpretations for incoming arguments? Test the use of several comparisons in one declaration. Keep the unbounded local suffix from [C089](../research/claims/C089.md). Pivot within eight unsuccessful attempts.

## First test. A candidate has to cover the saved fields

Work in any one table with e:e and (p,e,e), (e,p,e) for all p. Use [the earlier marks and predicates](2026-12-15-recovery-under-further-contractions.md#first-test-make-the-condition-independent-of-proof-choices). To recall, fix the marks on axioms, product rules and lambda introductions and the extra assignment field on each lambda. Q requires recovery after every further reduction at every position in every allowed R-valid choice of local declarations. S requires a marked reduct with Q. S is invariant under marked conversion, with ordinary support. The letters D and R denote ordinary and reduction-only typing.

Here the entire ambient context is a formal telescope Δ with ordinary sortings and at least one pointwise convertible R-valid realization. Call such a telescope supported. At a world Δ consider marked expressions with an ordinary typing in Δ. The ordinary assignment is determined up to conversion by the marks. A further world is any supported extension by more declarations. The earlier variables are retained. These choices include every binder extension needed in a marked proof once the domain has S. The domain then handles at the required sort and one can use an R reply there. S is preserved by these weakenings. No test requires one new context to work at every free variable.

Use **families** of marked terms in these worlds. A candidate is a family which

* is contained in S and contains each term in S with no lambda reduct,
* is preserved under weakening to a further world,
* is invariant under marked conversion when both terms are ordinarily typed at convertible assignments.

All sets can be taken in a larger universe, using fresh names. Top is S and bottom consists of the indicated neutral terms in S. These are candidates. In particular neutrality reflects along reduction by confluence. For a neutral term in S, application to another term in S is neutral and in S whenever ordinarily typed. Indeed choose Q reducts of both and use neutral application for Q. No sorting of the actual R assignment of the result of application is needed.

Given a candidate D₀ and candidates Rᵥ indexed by an arbitrary set of possible input values v, define the product candidate by requiring S and the following test. In every further world, at every ordinary product assignment of the weakened term respecting its marks, accept each ordinary argument at the domain belonging to D₀. Require the application to belong to Rᵥ for **every** v. It is enough to test ordinarily sorted products convertible to the available assignment, by ordinary conversion. This defines a candidate by the neutral application fact, transitivity of extension and conversion invariance in the result candidate. For the last condition use the same product assignment and the same operand on both sides. The actual dependent application assignments are then identical.

We will interpret *generic* types by candidates in this sense, independently of the ordinary type check on any particular application. For example a product predicate only has to inspect the application tests the actual ordinary typing allows. This does not turn a failed ordinary comparison into an admitted one.

## Second test. A value for a lambda binding into a product domain

A value can remember an arbitrary operation on candidates. To avoid a circular definition, the operation takes a **candidate**, not the program for it. We also permit a single use of an entire input program before taking its candidate. The following small language suffices.

* Values are atoms [P] for candidates P and programs fun(K). Decode an atom as P and a program as top. Write D(v) for decoding a value v in formulas below.
* A program body K is a hole, a constant value, a left or right application of a body to a constant value, or seal(F,K) for an arbitrary function F from candidates to candidates. These are finite trees, counting functions and candidates as labels. A body has at most one hole.
* Application of an atom to a value gives [top]. Application of fun(K) to v evaluates K at v. A hole returns v, a constant returns its value, the two applications have the indicated order, and seal(F,K) returns [F(D(w))] after K gives w.

This application is total. Count one for each constructor, including left and right application, and count the constant values recursively as well. In an evaluation tree of applications of values, replace an application of a program by plugging the given value into its body. The program constructor and application node disappear and the input occurs at most once. A constant body gives just its value. A seal at a value evaluates to a single atom. An applied atom also gives a single atom. Each reduction strictly decreases size, so evaluating the arguments before each application terminates. No limit is imposed on the **mathematical** operation represented by F. These are set functions, without an assumption of decidability. All candidates were defined before mentioning programs, and the set of bodies uses the already available set of functions on candidates.

### Giving values to syntax

In a valuation ρ of the free variables by values use the following interpretation V.

* Use ρ at variables, [top] at sorts and value application at applications.
* At Πx:A.B return the atom of the product candidate with D₀ = D(V(A,ρ)) and Rᵥ = D(V(B,ρ[x:=v])) for every value v.
* At λx:A.b use a program when one of the rules below applies. Otherwise give [top]. The annotation is ignored in this interpretation, but retained in all typing and recovery requirements.

Here are the rules in priority order.

1. **Constant.** If x does not occur free in b, return a constant program for V(b,ρ).
2. **One use along applications.** If there is exactly one free x in b and its path from the root passes only applications, use a body with a hole at x, using the values of the side subterms as constants. This includes the identity. Write K for that body.
3. **Bare product components.** Let b be a product and suppose the path to each free x passes only products. Use the program sealing the input with

       F(P) = D(V(b,ρ[x:=[P]])) .

   The same candidate may occur many times with different variances.
4. **One computed component.** Let b be a product with exactly one free x. Follow its path through as many initial products as possible. Let M be the next subterm, which must have one use along applications as in rule 2. Require that no variable bound by the traversed products is free in M. Make K for M as in rule 2. Seal K with the operation

       F(P) = D(V(b[y/M],ρ[y:=[P]])) ,

   where y is fresh and only the indicated occurrence of M is replaced.

In the fourth rule M contains an application, since rule 3 would otherwise apply. Thus b[y/M] is smaller than b. All clauses are structural or use a smaller size and all uses of arbitrary valuations range over the fixed set of values. In rules 3 and 4 the seals compute functions on candidates by interpreting smaller expressions, even though those expressions can themselves use arbitrary programs. There is no interpretation of an unbounded input program **inside F**. It receives only the candidate produced by the body.

### Substitution and the beta equations

For simultaneous capture-free substitution θ and any ρ,

    V(tθ,ρ) = V(t,x ↦ V(θx,ρ)) .

Induct on size. Product comparison is pointwise under any common value at the fresh binder. At a lambda the paths to its own parameter are unchanged by substitution for the other variables, since the inserted images are fresh for that parameter. The test for occurrence of any intervening product variable in M is unchanged for the same reason. The rules and the application and product contexts in them therefore agree on both sides. Compare each side subterm by induction, and in rules 3 and 4 compare F at an arbitrary P. Replacing M by the fresh variable commutes with the outside substitution. Here and in these equations the value of an expression depends only on the free variables that occur in it, by the same size induction.

For each of the four rules we have equality of the **whole values**

    V(λx:A.b,ρ) applied to v  =  V(b,ρ[x:=v]) .

The first two cases follow by evaluating the indicated bodies. In rule 3 only the candidate of x affects the product value. Induct on the product paths. At a domain use equality of decoded candidates, and in a codomain use that equality under all values of the binder. The product result is an atom. For rule 4 evaluate M by K outside those binders, which is possible by the freshness test. Substitution and the bare component argument at y give the result. In particular these equations allow genuine negative dependence on an input candidate, for instance at λx:e.Πy:x.e.

The equations do not automatically give congruence under **other lambdas**. A beta step in a body may change which rule is chosen. For comparisons of two given expressions one can instead establish their value equality directly, reducing outside lambdas by these equations. Congruence in application and product positions holds by the defining clauses, using arbitrary valuations under a product binder.

## Third test. Interpret a normal generic proof

For any raw expression A write ⟦A⟧ρ for D(V(A,ρ)). Take an N proof of m:T with its marks. Give its variables marked ordinary images in a supported formal telescope by an ordinary typed substitution σ. Independently choose a valuation ρ by values. Require for each variable x:A that its image belong to ⟦A⟧ρ. Then the marked mσ belongs to ⟦T⟧ρ.

Prove this by the N derivation, retaining the separate domain, body and return premises at a lambda by inversion of its exact formation proof. Use all supported formal target telescopes. At variables the assertion is the hypothesis. Sorts have Q and a sort assignment has candidate top. Weakening restricts the data. At application use the product test at the actual ordinary product assignment and argument, with the value of the generic argument under ρ. The substitution equation gives exactly the interpretation of the generic instantiated return.

A product's domain has S by induction. Extend the formal scope by the instantiated declaration, with support as in test one. The fresh variable has Q there. In any actual realization its assigned type is convertible to the required one and a join gives a reply. It has no lambda reduct, hence belongs to every candidate. Weaken all old data. Apply the codomain induction with any value for the variable and use [S at the two components](2026-12-15-recovery-under-further-contractions.md#second-test-which-contexts-must-be-fixed) to give S of the product.

For a lambda do the same, including the induction on the saved return. This gives S at the root. In a product test in any further world the product being used is convertible to the actual assigned product. The argument therefore has an ordinary typing at the written instantiated domain by ordinary conversion. Give it any required value v. Apply induction to the body with this argument and v. The application contracts to precisely that marked instance. Its assignment is convertible to the assigned return of the test by product injectivity and ordinary substitution. Transfer candidate membership back by marked conversion. This proves the claim, including the case of a bare assigned sort with no axiom. In particular no reduction on a marked field was identified with an expansion of its erasure in R.

### At a projection

Use exactly the restricted data in [the last-projection test](2026-12-15-recovery-under-further-contractions.md#eighth-test-return-to-closed-normal-syntax). Write Zⱼ for the earlier variables, Cⱼ = ΠZⱼ.Xⱼ, and take

    cⱼ : Cⱼ → Yⱼ         qⱼ = λF:Cⱼ.F q₁ … qⱼ₋₁ .

Require an N sorting at e of both Xⱼ and Yⱼ over Zⱼ, the given closed normal Q actuals, with R assignments convertible to the specialized declarations, and Xⱼ(q) ≡ Yⱼ(q). An empty earlier list is allowed. Use **coherent marked copies** throughout. The arguments written inside each qⱼ must be exactly the earlier marked qᵢ weakened under F, and their marks must be closed. Equality of plain forms would not suffice for the head contraction in a candidate. We can impose this restriction on the equivalent test since the projection construction in test eight of the preceding note uses precisely those marked copies. No reductions in the local declarations are dropped. In particular they can be part of Xⱼ and Yⱼ under products.

For a list of values ρ for these variables call it admitted if each marked qⱼ belongs to the candidate for its declaration under ρ. Start with the empty valuation. Given two admitted valuations γ,δ for Zⱼ, suppose

    ⟦Xⱼ⟧γ ⊆ ⟦Yⱼ⟧δ .

Then δ extended by **any** value for cⱼ is admitted. The projection has S since it has Q. In its product test take an incoming F at Cⱼ by ordinary conversion, in the product candidate for Cⱼ. This last candidate is independent of the valuation, as Cⱼ is closed. Apply its test to the old actuals with their values in γ. Each ordinary application is available by converting the actual's assignment to the specialized declaration using ordinary substitution in the telescope sortings. The result F q₁ … qⱼ₋₁ belongs to ⟦Xⱼ⟧γ. Transfer by inclusion and then by the head contraction of the projection. The assignment of this application is convertible to the required one. There is no constraint on the value supplied for F, because the return Yⱼ is independent of it.

Thus at the end of such a construction the preceding N lemma yields S for **every** indicated E(q). This is the S counterpart of the [two valuations in the graph test](2026-12-15-reducing-exact-proofs.md#fourth-test-a-finite-check-on-the-projections). The new values can use the inputs to compute negative as well as positive components of a product.

### The first comparison

At the first parameter X₁ and Y₁ are closed normal convertible terms, hence identical apart from naming. Their values agree. So the empty valuation admits this extension with **any** choice of value. More generally one sufficient condition for a whole list is to take the actual program values vⱼ of the closed qⱼ, in order. Each is a program sending its first input u to u applied successively to v₁,…,vⱼ₋₁. This is rule 2. If the values of the two plain specialized returns are equal at each comparison, substitution gives the required equality at the common valuation of preceding parameters. The same conclusion follows if only the decoded candidates have the required inclusion. This argument does not analyze a conversion by replacing an arbitrary program with its erasure.

In particular a least failing list in this restricted, coherent version of the test has length at least two. The result here is S. A single R reply by exact substitution would not have sufficed.

## Fourth test. Two applied occurrences in a product

There is no reason to stop at one computed component. Add a body construction

    collect(F,K₁,…,Kₙ)       F : Candidatesⁿ → Candidates .

On input v evaluate every Kᵢ on that same v, and apply F to the tuple of their decoded candidates. Return the atom of that result. This allows replication of v. It does not apply one of the returned programs to another.

The totality proof needs a change. Give every value and body weight one plus the sum of the weights of its children, with all candidate and function labels of weight zero. Bound a body evaluation by the weight of the body plus the weight of the input, and application by the sum of the weights of the two values. These are bounds on **output weight**, not total work. Prove termination and both bounds together by induction on the respective sums. Applying a program enters a body of strictly smaller weight. In an application body first evaluate the inner body by induction. The sum for the ensuing application is at most the original sum minus one, since the body constructor contributed one. This works for both argument orders. In collect, every component can be evaluated by a smaller sum and there are finitely many. Its final output weighs one. A seal is the unary case. Holes, constants and applied atoms are immediate.

### Rule for collecting components

In a literal product b, walk through product constructors only. Each maximal remaining component M containing x must have just one use along applications as in rule 2, and none of the traversed product binders on its path may occur free in M. Bare x qualifies. Other components have no restrictions. Use this rule in place of rules 3 and 4. Record the bodies Kᵢ of all qualifying occurrences, allowing different programs at different occurrences.

For F replace the indicated Mᵢ by separate fresh names yᵢ and evaluate the resulting product with yᵢ valued by the atom of the ith input candidate. Take the decoded result. The definition is by smaller size when some Mᵢ is compound. When they are all bare x use the product subterms directly, with the same input candidate for x as in rule 3. Equivalently implement F by recursion down the indicated product tree, using the ith input candidate at each selected position, the existing interpretation on the smaller untouched components, and the product candidate at every product, including the universal test on the fresh binder's value. This defines F even on tuples with unequal entries at bare occurrences.

The choice depends only on paths to x, the constructors there, and the occurrences of intervening product variables in Mᵢ. Thus the substitution proof goes through with the same collect node on both sides and pointwise equality of F at every tuple. For the beta equation evaluate all Mᵢ on the same input. None require knowing the later product binder values. Each corresponding position in the product tree uses only the decoded result, so the computed atom is exactly the interpreted product. All other arguments of test three still apply.

### An input not separated by an inverse

In ★ take e = ★ and put

    D = e → e         A = D → e
    L = λh:D.Πu:h e.Πv:h (e → e).e
    X₁ = Y₁ = A       c₁:A → A       q₁ = λz:A.z
    B = Πh:D.c₁ L h
    G = Πh:D.Πu:h e.Πv:h (e → e).e
    X₂ = B → B       Y₂ = G → G
    C₂ = Πc₁:(A → A).X₂
    c₂:C₂ → Y₂       q₂ = λF:C₂.F q₁ .

All generic types have exact N sort e. In particular L:A since each of the two uses of h returns e. The terms B and G have generic sort e and B(q₁) reduces to G. For the actual q₂, under F:C₂ the application has R type X₂(q₁), reducing to Y₂. Use that normal Y₂ as saved assignment and introduce. The required Q assertions hold by the N proof on the domains and saved fields and neutral application in the body. This is a genuine two-parameter input with a nonliteral comparison.

The value of q₁ is the identity on values. For **every** value at h, the collect program for L takes the two applications of that value to the values of e and of e → e. Its result is the atom for the required product. Thus B at the identity value and G have equal values, and so do X₂ and Y₂. Every N test body of sort e with this supply has S.

This calculation uses the very pair of arguments for which the [simultaneous inverse fails](2026-12-15-products-as-programs.md#eighth-test-several-different-uses-of-one-input). We do not need to realize every pair of output candidates by one program for h. Both occurrences receive one and the same actual value, and the comparison only asks that its two results agree across the two expressions. The older arity-only test also fails here. The two occurrences of B put c₁ at arity two in opposite variances. Against the product in G the bit on that side must be zero in one comparison and one in the other.

## Fifth test. An obstruction already at two projections

Trying to allow two full copies in one application is different. In fact there is an obstruction to any interpretation by a **total** operation on our values that retains all the seals of test two. It already occurs with data that pass the S test.

Use ★ and write

    F = ΠX:e.X → e        A = F → e         L = λh:F.h F h
    X₁ = Y₁ = A           c₁:A → A          q₁ = λz:A.z
    B = Πh:F.c₁ L h       G = Πh:F.h F h
    X₂ = B → B            Y₂ = G → G
    C₂ = Πc₁:(A → A).X₂
    c₂:C₂ → Y₂            q₂ = λz:C₂.z q₁ .

These are N generic data since h F has type F → e. The actual comparison B(q₁) ↠ G uses only the identity and one application of L under the binder. As in test four, Y₂ is an available normal saved return for the second projection by R assignment reduction, and the indicated marked actuals have Q.

Let u = V(F) and write vw for application of values. There is **no** value d such that

    D(dv) = D((vu)v)    for all values v.

The two candidates top and bottom differ. For instance the normally typed identity on e has S in the empty context and is a lambda. Choose a fixed-point-free function N on candidates by sending top to bottom and every other candidate to top. If d worked, form the program r which on input v seals the candidate of dv with N. This uses one application and a seal. Form the constant program w returning r on any input. Then

    D(dw) = D((wu)w) = D(rw) = N(D(dw)) ,

a contradiction. In particular for **any** valuation of c₁, taking d to be the value of c₁ L cannot give pointwise equality of the interpreted product bodies with the same value at h. Nor can a total program representing arbitrary duplication at this typed occurrence be added while keeping these operations. This argument uses arbitrary labels on seals, including N, and the quantification over *all* values, not just encodings of actual terms.

### Match the sets of tests instead

Nevertheless all the indicated N bodies E:e in the two-parameter telescope have S after the supply. For c₁ choose the constant program returning the identity program. Test three allows this value independently of the concrete identity actual. Then d is the identity, so D(dv) ranges over **all** candidates, by atoms. Independently D((vu)v) also ranges over all candidates. To realize any P use for v a constant program returning a constant program returning [P].

At the two products B,G the domain predicates are the same. For a fixed actual argument in that domain the codomain test quantifies over the whole set of values at h. By equality of the ranges it therefore requires exactly the same set of memberships on either side. Hence the product candidates are equal. This also gives equality at X₂,Y₂. Use the projection step of test three. This proof allows simultaneous negative and positive uses of the two compared products.

In the fixed row comparison of [the earlier graph](2026-12-15-reducing-exact-proofs.md#fourth-test-a-finite-check-on-the-projections), c₁ at arity two faces a bound variable at arity two. The bit on the B side has to be zero for one inequality and one for the other. The new argument changes the comparison under the product rather than solving those incompatible inequalities. The diagonal is a limit on one way to compare, with a **positive** answer for the very same input.

## Sixth test. Independent observations of the same input

The range argument also works when one value has to supply several different responses, even to arguments at the same arity. Here is a version that keeps the programs, including the diagonal obstruction.

Add a tag at the root of **every** value, including the constant values used inside a body. A tag is a beta class of plain raw expressions with free letters drawn from an unlimited alphabet. No typing is required. Tag a syntax value with the class of the syntax after simultaneous substitution of representatives of the tags for the free variables, avoiding capture. This works also at a lambda, product and sort. At a variable it retains the original tag. In particular tags are independent of the marks and of all candidate and program data.

Application now always sets the root tag of its result to the application of the two input tags, overwriting the root tag computed by the old clause. Internal evaluations still work with full tagged values. A freshly computed atom such as a seal result can use a fixed dummy tag up to the indicated overwrite. The old decoding ignores the root tag. Also allow a value with a table T from tags to candidates in place of a program or atom. Its decoding at tag t is T(t). When applied, it returns the same table with the new root tag.

This addition keeps totality. A table has weight one and applying it returns weight one. Substitution of syntax holds for tags by composition of raw substitutions, and for all program data by the earlier proof, including the constants used inside programs. Use a fixed dummy tag for fresh input atoms in the definition of the functions on candidates in product clauses. The beta equations for lambda programs hold at the root tag by raw beta, and at the remaining data as before. More explicitly, a one-use body evaluates to the full tagged result in the extended valuation before the final overwrite. At a product, each observed component gives the correct decoded candidate, including any table lookup. The product construction uses only these candidates and returns an atom. Its correct outer tag comes from the overwrite. The new tags on the intermediate products in the product tree are immaterial to its decoded result. As before no assertion about congruence under arbitrary lambda bodies is needed. The diagonal of test five survives. The program r seals to an atom independently of r's own root tag, so applying the retagged r to w gives the same decoded contradiction.

### Comparing ranges

Consider a product Πh:T.B and a fixed earlier valuation. Write its body as a product tree with holes at selected leaves. Paths to the holes go through products only. Require each hole filling independent of all the intervening product variables, and all the remaining leaves independent of h. Identify identical repeated fillings. For any input value v at h there is a tuple of decoded candidates at the distinct holes. The candidate for the body depends just on this tuple, with the other leaves and valuation fixed. This is the product-tree induction of test four. Thus between two such products it suffices to match

* the domain candidates,
* the two product trees, including how repeated holes are identified and equality of the untouched leaf candidates at all corresponding binder values,
* the **sets** of tuples attained as the one value at h varies.

The last condition gives equality of the ranges of body candidates. The test at a fixed ordinary argument uses all of that range. There is no requirement to find an object-language term for v or to keep v the same between the two ranges.

For example if every distinct filling has form h U₁ … Uₖ (possibly with k zero) and the resulting tags are pairwise distinct with a fresh letter as h's tag, the set of tuples is the full product of the candidate sets. Use that fresh letter with one table assigning any prescribed tuple at those tags, and top elsewhere. The tags of the arguments can themselves use h without any restriction on duplication. Sharing a letter creates no recursion on the table. This same reasoning works for other fillings whenever their **value data** for this choice of h retain the input table with pairwise distinct result tags.

### Joint example

In test five replace B and G by

    B = Πh:F.Πp:h e e.Πq:h e (e → e).c₁ L h
    G = Πh:F.Πp:h e e.Πq:h e (e → e).h F h .

Both added domains have N sort e. The previous R proof for q₂ and its Q justification still apply since B(q₁) reduces to G. Use for c₁ the constant program returning the identity program, giving c₁ the tag of q₁. All other arbitrary program tags can be fixed. For h a fresh letter with a table, each of the two common domains retains that table. So does the last leaf on **both** sides. On the left the program for c₁ L returns the input data, with the final tag of q₁ L h. Hence on both sides the tags of the three observations have representatives

    h e e          h e (e → e)          h F h .

These are distinct normal expressions. The set of triples on either side is therefore the entire cube of candidates. The two product candidates agree and test three gives S. This compares domains that use the same variable at the same arity on different arguments, together with a positive occurrence for which **no program gives equality of the decoded final leaves for every common input value**. No bound on the local suffix of an N test is involved.

## Seventh test. Compare chosen products by their raw conversion class

There is a simpler second interpretation for comparisons at **many** different projections. Keep the candidates of test one, discard the programs and use values (t,P) where t is a raw tag as in test six and P any candidate. Decode by P. Fix one function R₀ from tags to candidates. Return the raw tag of the substituted syntax as before, and for the candidate use

* the given one at a variable, top at a lambda or sort,
* R₀ of the resulting tag at **every application**,
* the product construction of test one at a product, quantifying over all pairs for the binder.

Structural substitution follows as before. At application it is just composition of raw substitutions and lookup at the same resulting tag. The product case uses all the same pairs at the new variable. This is enough for test three. In using this version at the projections take for cⱼ the tag of qⱼ and any candidate. In particular, two generic applications convertible after the earlier supply get the same predicate, **even under further product binders** at matching values. No beta equation for all raw syntax is being asserted here.

Here is one family of choices of R₀. Say a product has *constant sort return* if its codomain converts to a literal sort. Use the entire raw class, so that the extra binder is immaterial. For a class t with such a presentation write d(t) for the tag of the domain. These definitions are independent of representative by confluence and product projection. For any class t with only finitely many consecutive such domains, put

    R₀(t) = top                                      at length zero
    R₀(t) = Prod(R₀(d(t)),top)                      otherwise.

Prod here has a constant result predicate. For an infinite sequence of such domains one solution is to use one candidate B satisfying

    B = Prod(B,top).                                 (1)

We prove a sufficient condition for existence in test eight. Even without that condition, any fixed candidate will do at infinite length if one only needs the displayed recursion at finite lengths. Deciding length is not required to define a set function.

### A sufficient condition on the projection comparisons

Use one interpretation for the entire list. Compare Xⱼ,Yⱼ before the supply. Walk down two literal products in parallel, comparing both domains and both codomains. Stop at two identical variables, two sorts, or two applications. At any other stop require each side to be generated by

    W ::= sort | application | Πx:W.sort .

The arguments inside applications are unrestricted. For this last clause use (1), or require that every literal product traversed by this grammar have finite length in the preceding sense at all the tags under consideration. These tags come from the actual earlier q's and **arbitrary** substitutions of tags for the new product binders. A sort has length zero.

The compared predicates agree. At corresponding positions the supplied raw terms convert, by product projection. Tags agree after arbitrary common substitutions for the fresh product binders. The ordinary typing need not survive this last raw operation. Each W decodes to R₀ of its tag by structural induction using the recursion at the product. For the other stops use the common valuation or definition directly. Reassemble upwards using equality of the domains and pointwise equality of the return predicates. By test three every admitted E(q) has S. This includes all occurrences of the same projection with different variances and imposes no limit on local declarations.

For the finite case one can also allow products returning **applications** when their tags always have a literal sort representative. Taking a fresh letter as tag of the new binder gives the required open constant sort return up to conversion. The predicate of that return is top at every new value. With that condition the very same proof works. No restriction on the arguments or on the number of contractions to the sort is necessary.

### Why arbitrary tags matter

Take the data of test five with

    L = λh:F.(h F h → e)       G = Πh:F.(h F h → e) .

Keep B = Πh:F.c₁ L h and the rest of that example. Again these are N data, B(q₁) reduces to G and all the same R and Q checks apply. The new comparison matches the application c₁ L h against the product h F h → e. This is a W comparison. Its field h F h has **arbitrary** tag, since h can have the tag of a function returning an arbitrary expression after two arguments. In particular take the raw terms

    g = λx:e.(x x → e)          t = g g .

These are untyped tags. We have t ↠ (t → e). Using the tag of λa:e.λb:e.t for h gives exactly this t at the field. Satisfying the recursion for every such tag would force R₀([t]) to solve (1). The fact that a specific ordinary closed instance is harmless gives no finite length bound on this range of raw substitutions.

This is a stress test of the proposed interpretation. The particular example also works by the table argument, since h F h can range over all candidates and one can give c₁ a program returning the seal P ↦ Prod(P,top) at input L. Thus it gives no evidence for the *necessity* of (1) to admit that list.

## Eighth test. One negative equation forces an ordinary cycle if it fails

In an arbitrary specification use (1) with the candidates of test one. We have the following alternative.

* Either (1) has a solution,
* or some ordinarily sorted type returns to itself up to conversion after a **positive odd** number of consecutive domain selections. Moreover every type class on that cycle supports a failed application test as specified below.

In particular if there is no [uniform ordinary fixed point in ★](../research/claims/C023.md), the sufficient condition in test seven works with **no length condition** on the W comparisons. The [product cycle argument](2026-12-15-reading-a-product-cycle.md#first-test-what-counts-as-a-return) applies to the second alternative even for another specification. The alternatives need not be exclusive.

### The proof

Let F(C) = Prod(C,top). It reverses inclusion. Candidates form a complete lattice under inclusion. Intersect any nonempty family, using top for the empty intersection. For unions use bottom at the empty family. Take L the intersection of all C with F²(C) ⊆ C. By monotonicity F²(L) ⊆ L and F²(L) is itself one of those C, so F²(L) = L. Set U = F(L). Then F(U) = L and U is fixed by F², so L ⊆ U.

Use raw beta classes of assignments as vertices. For this purpose take variables as names in a single alphabet, preserving old names on extension. A **gap** is an ordinarily typed marked term in U outside L in some world. Its vertex is well defined by marked uniqueness. Include just vertices attained by gaps. Every gap f has a test, in some further world, of the following form.

    f : Πx:A.B′       a : A       a ∈ U outside L       f a outside S .

Here f is weakened, the typings are ordinary, and f and a both have S there. Indeed f fails F(U) despite having S, so such a test exists with a in U. If a were in L the application would have S by F(L). The ordinary product assignment can be taken sorted, as in test one.

Draw an edge to the class of A. This target is again a gap vertex and is **unique for the vertex**, even at different gaps or in different worlds, by product projection. No renaming or actual argument is supplied in choosing this domain. Any directed cycle is therefore a genuine ordinary domain cycle. Start with the sorted product at the first test. If its domain class has another edge, the domain reduces to a product by confluence. This product has an ordinary sorting in the original world by subject reduction. Continue by generation. Product projection identifies each new domain class, even if the gap furnishing its edge originally used other declarations. Only an equality of raw classes, with the original names, is required. We do not claim that one world contains all the failed applications.

Suppose there is no odd cycle. Colour these vertices with two colours, reversing on each edge. In detail write d for the unique successor. In each component, where two vertices are related if some forward iterates coincide, choose one origin o. Compare v to o by dⁱ(v) = dʲ(o) and use the parity of i+j. The relation is transitive by further iteration. Two witnesses give equal iterates of o at indices j+i′ and j′+i. A parity difference would give an odd return. Taking one more step gives the opposite colour at d(v).

At a term's assignment class use U for colour zero and L for colour one, taking L at all other classes. This defines a candidate C between L and U. The class is unchanged under extension and under the conversions required in test one. Thus persistence and invariance follow, and both bounds contain the required neutrals. We have L ⊆ F(C) ⊆ U. It suffices to compare C and F(C) at gaps. At colour zero all applications tested by F(C) have an operand at the unique successor, so C there is L and the test succeeds by F(L). At colour one take the displayed failed test. Its operand is at colour zero and belongs to C. This excludes f from F(C). Thus C = F(C). This proves the alternative, including the empty graph case.

In this proof applications at some ordinary product are used only to get the **domain**, never the dependent codomain with an actual already supplied. In particular the self-return by instantiation at ΠX:e.X would not give a domain cycle here. The [directed walks of C035](../research/claims/C035.md) allow later arguments and do not have a unique successor of this kind.

### What changes from strong normalization

The corresponding equation for the ordinary **untyped** candidates of [the strong normalization proof](2026-12-15-reducing-exact-proofs.md#second-test-p₀-cannot-itself-sustain-divergence) is impossible. It would require a candidate B consisting of strongly normalizing terms with

    f ∈ B    iff    f a is strongly normalizing for every a ∈ B .

For g = λx:e.x x and any a in B, the term a a is strongly normalizing. Therefore g a is strongly normalizing too. A path before the head contraction can reduce only a, and the contraction gives a reduct of a a. Thus g belongs to B. Applying to g contradicts nontermination. That untyped test admits a choice of operand at every function independent of any ordinary assignment. In (1) the ordinary domain check is essential to the colour proof.

This distinguishes the **equation** from the earlier operations. The examples in tests four through six still have a separate strong normalization proof. Use the untyped strong normalization candidates just cited, product testing all arguments in the domain predicate and all values, without a world or an ordinary restriction. Program evaluation and the range comparisons go through unchanged. At lambda and projection introduction expand the head step with strongly normalizing operands and annotation, by the candidate expansion argument there. At a projection the earlier operands are closed normal terms and the written annotation is normal. Thus the projection and N induction gives strong normalization in these examples independently of the S argument. The same interpretation change gives strong normalization for the finite-length version of test seven with arbitrary default at infinite length. This observation gives no such proof for the general W test using (1).

### Check on the graph step

This proof was run through Lean 4.33.1 on stdin in `formal/` at 600442b. It checks the two-colouring implication for **any** total successor on a set, including infinite sets. The assumption says every return has even length. The conclusion gives two colours and different values across every edge. The reported axioms are propext, Classical.choice and Quot.sound. The reduction from typing to this graph is informal.

```lean
import Std
namespace DomainOrbit
universe u
variable {α : Type u} (d : α → α)
def step (x : α) : Nat → α
  | 0 => x
  | n+1 => d (step x n)

theorem add (x : α) (i j : Nat) :
    step d (step d x i) j = step d x (i+j) := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg d h

theorem next (x : α) (i : Nat) : step d (d x) i = step d x (i+1) := by
  rw [show d x = step d x 1 from rfl, add, Nat.add_comm]

def comp (x o : α) := ∃ i j, step d x i = step d o j

theorem same (x : α) : comp d (d x) = comp d x := by
  funext o
  apply propext
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j,(next d x i).symm.trans h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j+1,(next d x i).trans (congrArg d h)⟩

theorem origin (x : α) : ∃ o, comp d x o := ⟨x,0,0,rfl⟩

theorem colour (no : ∀ x n, step d x n = x → n % 2 = 0) :
    ∃ c : α → Nat, ∀ x, c x < 2 ∧ c (d x) ≠ c x := by
  let o := fun x => Classical.choose (origin d x)
  have eq (x : α) : o (d x) = o x := by
    unfold o
    exact (show ∀ (C D : α → Prop) (p : ∃ a, C a) (q : ∃ a, D a),
      C = D → Classical.choose p = Classical.choose q from
        by intro C D p q h; cases h; rfl) _ _ _ _ (same d x)
  have w (x : α) : ∃ i j, step d x i = step d (o x) j :=
    Classical.choose_spec (origin d x)
  let i := fun x => Classical.choose (w x)
  let j := fun x => Classical.choose (Classical.choose_spec (w x))
  have h (x : α) : step d x (i x) = step d (o x) (j x) :=
    Classical.choose_spec (Classical.choose_spec (w x))
  refine ⟨fun x => (i x + j x) % 2, fun x => ⟨Nat.mod_lt _ (by decide : 0 < 2), ?_⟩⟩
  have parity (y : α) (p q : Nat) (r : step d y p = step d y q) :
      p % 2 = q % 2 := by
    have f (a b : Nat) (e : step d y a = step d y b) (k : a ≤ b) :
        a % 2 = b % 2 := by
      have z : step d (step d y a) (b-a) = step d y a := by
        rw [add,Nat.add_sub_of_le k,e]
      have := no _ _ z
      omega
    cases Nat.le_total p q with
    | inl z => exact f _ _ r z
    | inr z => exact (f _ _ r.symm z).symm
  have a := h (d x)
  rw [eq,next] at a
  have r := congrArg (fun t => step d t (i (d x)+1)) (h x)
  have s := congrArg (fun t => step d t (i x)) a
  simp only [add] at r s
  rw [Nat.add_comm (i x)] at r
  have := parity _ _ _ (r.symm.trans s)
  change (i (d x) + j (d x)) % 2 ≠ (i x + j x) % 2
  omega
#print axioms colour
end DomainOrbit
```

## Status

**Historical EP remains open.** Tests one through eight are ordinary arguments, with independent readings of the candidate proof, the tagging and diagonal arguments and the domain-cycle implication. Review led to the explicit requirement on common marked copies at the projections and the fresh-letter check in test seven. Only the abstract graph step above is kernel checked here.

There is no claim that the universal fixed point exists or that it by itself would refute EP. In particular one application with a failed S conclusion need not fail H at that application. The comparisons here cannot settle general dependent returns. A bare bound variable can be given an arbitrary candidate, while the tag of an application in test seven forgets it. Even when that comparison can be matched, a product returning an application may need another argument test at an arbitrary instantiated type. The [paired binders](2026-12-14-head-test-limit.md) still preclude insisting on the head display inside every failure. The [printed rule](../research/claims/C001.md) is separately refuted.

**Next question.** For the product comparison at an application, can one allow a second, dependent test while keeping a unique successor for the negative argument choices? The actual argument used to instantiate the return and the declaration at which it needs recovery must still match, in an unbounded scope.
