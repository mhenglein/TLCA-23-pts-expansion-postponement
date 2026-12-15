# Erasing an operator at a whole application

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7727398236) · [Problem](../research/problem.md)

**Results.** [An evaluation order](#third-test-pass-a-list-of-computed-terms) protects an application tree under arbitrary reductions in any PTS. [Under Six](#consequence-under-six) this recovers normal judgments even over [declarations with no independent reduct](#seventh-test-a-declaration-with-no-independent-reduct). Erasing the last instruction at an arbitrary assignment would [already settle EP](#eighth-test-what-if-the-result-is-itself-an-argument). Historical EP and Six remain open.

## Plan before investigation

An [exact representation by names](2026-12-15-normal-names-for-declarations.md#seventh-test-two-simultaneous-restrictions) runs into a restriction on redex operators beneath binders. The [domain argument](2026-12-15-moving-a-product-through-a-call.md#fifth-test-the-delayed-paired-loop-no-longer-obstructs-naming) succeeds when a particular return stays put. Can we instead pass all the inputs to a function before asking whether a change to its assigned type mattered? Test the order of evaluation under arbitrary reduction, including reduction in a lambda before its argument arrives. Use [C112](../research/claims/C112.md), compare the [paired binders](2026-12-14-head-test-limit.md), and test the result at the enclosing introduction and on the original loss of [C096](../research/claims/C096.md). Pivot within eight unsuccessful tests.

## First test. Use the last argument

In any PTS say that a term j reaches a literal identity if j ↠ λv:L.v for some L. Require in addition that **every** lambda reduct of j is a literal identity, and that both facts hold after any ordinary substitution. This condition persists under reduction by confluence and under ordinary substitution by composition. In the mixed tables used there, apply this to the operators J in the [open representation](2026-12-15-normal-names-for-declarations.md#third-test-open-normal-inputs-to-a-head-computation). Under an arbitrary raw map of the local variables they have the form

    (λF:C.F q) (λZ.λΛ.λv:D.v) a

with the complete lists q and a for Z and Λ. Indeed for two generic types D,T of sort e with convertible images, take C = ΠZ.ΠΛ.(D → D) using fresh names, the old prefix Z and the entire local suffix Λ. Supply a fresh parameter of type C → ΠΛ.(D → T) by λF:C.F q. It is normal and ordinary conversion suffices for that typing. Apply the parameter generically to the second abstraction above and the variables of Λ. This gives a neutral normal term of type D → T. In any reduction after interpretation, only after both lists have been consumed can a lambda appear at the head of the whole operator. Its body is the last variable. This also covers empty lists.

For R, typing j m at V gives m some R assignment convertible to V. Indeed invert the application. The product assigned to j by R is also assigned in ordinary typing to the identity reduct by ordinary subject reduction. Introduction and variable inversion there show both fields convertible to L, with the return weakened. Thus the actual assignment of m is compatible with V. No uniqueness of typing is required.

More generally, say a term has a typing **up to conversion** to T when it has some R assignment convertible to T. If a typed subexpression on the function spine of an R judgment is replaced by one with a typing up to conversion to the old assignment, the whole application retains a typing up to conversion to its old assignment. At each application reduce the new function assignment to a product, then join domains with the operand's existing assignment. Confluence gives convertible returns on the unchanged operand. No sorting of any join is needed. Thus one can strip the operator j anywhere on this spine. When T is a sort the new assignment reduces to T itself.

### Some boundaries

* Replacing j m by m in an **operand** also gives a typing up to conversion of the enclosing application, by joining domains. The returned types agree up to conversion since j m ↠ m. This alone does not justify replacing j m inside a lambda. The new return may have no R-sorted reduct.
* Nor does this observation on a particular application tree immediately give the [C112 comparison](../research/claims/C112.md#the-comparison) on the tree. An arbitrary contraction of a different function could put that changed operand beneath a binder before the next test. Substitution in a dependent declaration can do the same.
* On the function spine itself, until the operator disappears, no step at j m can do anything except change the components or return the current payload. This gives control under arbitrary reductions.

## Second test. Expose a product only when needed

Write S ⪯ T in Γ for C112's Fits. Recall that this is the greatest relation on convertible pairs closed under ordinary substitution and left reduction with the following two replies. For each R sort of S choose T ↠ V with that R sort, continuing at S,V. If S is a product, given any ordinarily compatible argument choose a product reduct of T and compare the two returns at that argument.

For an ordinarily sorted application, inserting the operators of the first test anywhere along its left spine, **with the resulting term ordinarily typed at the same sort**, gives S ⪯ T from the changed expression S to the original T. Use all these pairs with right expansion and known comparisons. Ordinary substitution is immediate. A left step in an operator, or returning its payload, preserves the description. Another step is mirrored at the same place in T. While an operator still covers part of the spine no step can use the result of that operator application as a lambda. Ordinary subject reduction preserves the typings. When a sort is demanded, the first test strips all the operators and recovers that literal sort at T, giving the same pair. At a product on the left all operators are gone. This proves the assertion.

A single left spine does not cover an application inside an argument. One might try to put all the leaves of the tree in a telescope as variables, to be supplied **from right to left**. This order would prevent reducing a function in the body before its argument has been supplied. But the variable expression in the telescope can even be untypable. In ★ take

    i = λX:★.λx:X.x        H = ΠX:★.X → X
    i (★ → ★) (λv:★.v) ★ .

The expression has R sort ★. With variables p:H and X:★ for the first two leaves, p X g has assignment X up to conversion. No choice of g lets us apply that to a further argument. After the actual X is known an additional product appears. Thus a construction must allow a fresh choice of product **between** applications.

## Third test. Pass a list of computed terms

Here is an untyped calculation. An application tree has specified leaves t, which can be arbitrary terms. Process the right subtree first, the left subtree second, and then combine. Store a list s₁,…,sₘ in order, with the newest entry last. Each instruction takes the list as **separate operands**. Colons and annotations are temporarily omitted. All binders are fresh.

    Push(t) = λs₁ … sₘ. λP.λk. k s₁ … sₘ t
    Join    = λs₁ … sₘ. λa.λf. λP.λk. k s₁ … sₘ (f a)
    End     = λv.λd.v

Here Push is for a leaf, Join combines a right and a left result, and End takes the sole remaining value. At each instruction besides End supply two more arguments, first an expression for P which the computation ignores, then the **next instruction** as k. Supply one last dummy argument to End. Thus the program is a single left-associated application, starting with the first Push, with these extra arguments in order. There are no initial values. The types of the later instructions may differ completely from the earlier ones.

For instance, for (g x) (h y), use

    Push(y), Push(h), Join, Push(x), Push(g), Join, Join, End .

The first Join delivers h y to the next instruction. The second delivers h y and g x separately. Only the last Join assembles the whole term. In particular, when f of any Join is supplied, **a is already present**.

Allow arbitrary annotations. The computational positions must have just the syntax shown, with P unused there. In particular the t inside Push is weakened past the binders of that instruction and does not itself mention them. The later arguments are outside the earlier instructions. Full head computation with no internal reductions delivers the literal application tree T, stopping as soon as the final variable of End has been replaced and the dummy removed.

### All reductions

At any stage, including after arbitrary compatible reductions and raw substitutions, the current term can still finish those instructions to give a reduct of T with the same substitutions. More precisely, while unfinished it has the following form.

* One current instruction has consumed an initial segment of its binders. Its remaining lambda block is applied to the remaining inputs, including the unused ones, and then to the later operands. Subsequent instructions still have the displayed syntax. One may start with no consumed binders.
* The live data are completed subtrees in the current block or on its input list, and the leaves in future Push instructions. Each occurs once in the computation, ignoring annotations and unused operands. Data under remaining binders are independent of those binders. In Join after a and f have both arrived count the application f a as one completed subtree. It may reduce arbitrarily. Count the t of the current Push as data too.
* Decoding the state means finishing the computation by the indicated head contractions, leaving all live data untouched. It gives the tree built from these data, including all reductions already made inside them.

To verify the assertion, changes in annotations and in ignored arguments do nothing to the calculation. A reduction in a live term reduces the decoding in place. The other possible steps are the specified head contractions. Inside the current instruction k is a variable until its last step. Inside Join, while f is not yet supplied, the only pending application f a has variable head. Supplying f completes a subtree without changing the decoding. Supplying k starts the next instruction on the computed list. End keeps v under the dummy and finally releases it. There are no further cases. In particular reductions in a future instruction can change its annotations or leaf but cannot precompute an application using a parameter still to come. This proves the invariant by induction. It persists after ordinary substitutions on the ambient variables. If the entire computation has finished, decoding is just the current term.

Unlike a call by value restriction this argument makes **no evaluation assumption** on an opponent. The order is in the syntax of the program. It controls even reductions under unconsumed lambdas.

## Fourth test. A reply in any PTS

Suppose S is an instruction program as above and Γ ⊢D S:s. Its decoding T has that ordinary sort by reduction. Then

    S ⪯ T .

The result also holds with any of the extra operators of the second test inserted on the outside spine, assuming the ordinary typings there. The comparison proofs here and in the second test work even without an ordinary sorting of the program. Conversion follows from decoding, the substitutions are given and any request supplies its own R judgment. Our use below will have the sorting. This is a comparison for the **whole program**. It does not claim that the application of a proper prefix may be replaced in a lambda at its original assignment.

### Why the sorting reply works

Use the following block calculation. In an R judgment the subject is

    (λz₁:A₁.…λzₙ:Aₙ.b) v₁ … vₙ r₁ … rₕ .

Suppose b is an application tree built from the z's and opaque terms independent of **all** these z's. No condition on the annotations, the operands or the assignment of the judgment. Contract the whole displayed block against v₁,…,vₙ without reducing the data. The new subject has a typing up to conversion to the old assignment.

In fact inversion gives a typing of b at B in the telescope. The introduction products have their written domains. Inverting each application in order, each vᵢ has a typing up to conversion to Aᵢ with the previous actuals substituted. The result before the trailing r's has an assignment convertible to B with the same substitution. To see this even with reductions between introductions, compare the assigned nested product by conversion with the product over the literal A's ending in B. Each introduction and reduction preserves that comparison, and product injectivity allows the next argument to be substituted.

Now substitute the actuals in the typing of b retaining a typing up to conversion to the substituted assignment. At the variables use the given typings of the actuals, with any assignment reduction included in the comparison. An opaque term has its original typing after dropping the unused declarations by [R strengthening](../formal/FrontierResearch/Thin.lean#L72-L131). The assignment is independent as well by agreement, as in [whole-name inversion](2026-12-15-normal-names-for-declarations.md#first-test-invert-whole-names). At an application join the domain of the recovered function product with the assignment of the recovered operand, using the original application premises after raw substitution for the comparisons. This is the [lambda-free substitution argument](../formal/FrontierResearch/VisibleArgumentBare.lean) with independent leaves. Finally reapply all trailing operands by the first test. This proves the calculation without asserting R subject reduction for the individual steps.

Use the calculation on the **remaining** block of the current instruction, including when only k or the dummy is left. Its body has exactly the property required. In Join before f is supplied, f a is an application of a variable to a variable or an opaque term. After f is supplied the whole value there is opaque. Independence of that value from the remaining binders is essential. Each block contraction proceeds to the next instruction or ends the program. Hence from any R typing of the state, its decoding has a typing up to conversion to that assignment. In particular each literal R sort is recovered exactly.

### Comparison

Use all ordinarily sorted states with their decodings, allow right expansions, and include known comparisons. Conversion follows by finishing the program. Ordinary substitution and left reduction are covered by the invariant in the third test and ordinary subject reduction. A sorting request can take the indicated decoding itself as reply by the block calculation, continuing with that pair. There is no product request at an unfinished instruction, which is always an application. After End the members agree up to right expansion. This proves the comparison by C112. Use transitivity with the second test for the outside operators.

## Fifth test. Type the program generically

Use e:e with the rules (s,e,e) and (e,s,e) for every s, including e. In particular ★ and Ω⁺ qualify. Use the [open representation](2026-12-15-normal-names-for-declarations.md#third-test-open-normal-inputs-to-a-head-computation). We restate its conventions to specify the inputs.

* Work in an ordinary Γ with an ordinary local extension Λ. A normal generic telescope Z has normal images q in Γ with ordinary typings at its successive interpreted declarations. It includes a parameter p:H at H = ΠX:e.X → X with image the polymorphic identity. Include representatives of the Γ variables with their own variables as images.
* A normal local telescope Λ₀ represents Λ with each variable interpreted by itself and declarations convertible after the earlier images. Write θ for q followed by these local variables. Further additions to Z before Λ₀ are allowed. Use N to mean proofs by the common rules with normal syntax and assignments throughout, including N sortings of the generic declarations. When we require an N sorting of an assignment it is a separate requirement.
* The open representation supplies an N expression of literal sort s for any ordinarily s-sorted expression in Γ,Λ, interpreting to it up to conversion. It works also with additional ordinary binders represented by already chosen N declarations at convertible types. Only the auxiliary types will use this freedom of conversion.

Fix a binary application tree T of ordinary sort s in Γ,Λ with at least one application node. Choose the ordinary generations for each node. Thus each operand position has an ordinarily sorted required assignment. A node with an assignment chosen by its parent need only have its natural assignment convertible to that requirement, with ordinary conversion available. We require for each leaf t

    N ⊢ t₀:U       N ⊢ U:u       t₀θ = t       Uθ ≡ required assignment .

Here N judgments use Z,Λ₀. **Literal** interpretation of t matters. In particular one can take local variables by lookup and any normal leaves independent of Λ by enlarging Z by variables with those images, provided they have ordinary typings in Γ at assignments convertible to the requirements. For the latter choose ordinarily sortable assignments in Γ and represent their sortings over the prefix. Actuals need only ordinary typings. Lambda leaves depending on Λ are allowed with the same displayed N data.

**Construction.** There is an N expression E:s with

    Eθ ↠ T          and          Eθ ⪯ T

in Γ,Λ. This is independent of Six. The first conclusion alone would not imply the second.

### Represent the lists separately

Associate to each list of completed values a telescope Σ of normal declarations with N sortings in Z,Λ₀. Keep these declarations independent of other entries of Σ. Their interpreted types must agree up to conversion with chosen ordinary assignments for the values. For each instruction one can choose a new such input telescope by the open representation. For Join choose the last two **together** by representing an ordinary product obtained for f in typing f a. Use A for the represented domain and Πx:A.B for the represented product. The two entries are a:A,f:Πx:A.B, in this order. Ordinary generation, conversion at the preceding choices and representation of B under x:A give the required agreement. The original product formation rule suffices. In forming these choices we only use the intended ordinary terms before reductions.

After consuming the input list define the output telescope Θ in the extension by that list. Keep all unaffected types. Push(t) appends U. Join replaces the last two entries by one of type B[a/x]. In the term list w for this output keep the corresponding variables, appending t₀ or f a respectively. Then w has precisely those assignments by N. Because a is a variable the instantiated type B[a/x] is normal with its N sorting. At the intended actuals the types in Θ agree by conversion with the next instruction's input types. This last assertion concerns the **actual** inputs only. In particular B[a/x] can expose a new product there.

### The types of the instructions

For Push or Join use the term

    λΣ. λP:(ΠΘ.e). λk:(ΠΘ.P Θ). k w .

In P Θ use the successively bound variables of Θ. In k w use the values just specified. Its assignment is

    ΠΣ. ΠP:(ΠΘ.e). Πk:(ΠΘ.P Θ). P w .

The types inside Θ depend on the current Σ but not on earlier entries of Θ. Thus the successive applications of k have normal assignments throughout, even for a literal lambda among w. The expression P w stays neutral with an N proof at e. Formation and introduction give N proofs of the term and the displayed assignment's sort e, by the mixed rules. In particular no formation of a function type from U to itself has been assumed.

Use End = λv:s.λd:e.v at assignment Πv:s.e → s. There is some axiom s:p₀ because T is an ordinary application at s. The application result has a sorting by generation and substitution, so its convertible literal sort is sortable by ordinary reduction. The mixed rules give the assignment sort e, including for p₀ different from e. The dummy binder avoids needing a rule at (p₀,p₀).

For the instruction following each output, write its N assignment as ΠΣ′.R′. Use as predicate operand

    M = λΣ′.R′ .

It has N assignment ΠΣ′.e with N sort e. After interpretation and on the actual completed list, this assignment compares with ΠΘ.e. The instruction itself has the required type ΠΘ.M Θ up to ordinary conversion by reducing M on the variables. This verifies the match for each output independently, including the last one. In detail, start with the first instruction and its empty list. If the current prefix computes to an instruction already receiving the intended input list, its ordinary assignment is convertible to that instruction's instantiated assignment. Apply the predicate and the next instruction using these two conversions. The resulting assignment compares with R′ at the actual output list by the equation for M. The head steps send precisely that list to the next instruction. Induction gives a final prefix with ordinary assignment convertible to e → s.

### One outside spine

To type the successive applications generically use [the function-only operation](2026-12-15-normal-names-for-declarations.md#third-test-open-normal-inputs-to-a-head-computation) in Z,Λ₀, using the first test for this local suffix. More explicitly given generic f:S and a:U with S and U of N sort e, suppose Sθ converts to an ordinary product with domain Uθ and body of sort e. Represent its body by B₀ of N sort e under x:U. Change f by J to the product

    Πx:U.B₀[p U x/x]

and apply to a. Its N assignment B₀[p U a/x] and the separate N sorting follow by normal neutral substitution. The interpreted assignment compares with the required instance. This inserts an operator on the left only. All predicate and instruction operands above meet the sort e requirement, as do their corresponding returns. Use this operation in sequence. For the last dummy, change the prefix directly to e → s by J and apply to e, obtaining the exact assignment s. Each added J is supplied by the normal projection of the first test. No marks occur on the live terms in the instructions.

The resulting E is normal. After interpretation these extra operators lie entirely on the outside spine. The unmarked program has ordinary type s by the predicate calculation. Head contractions deliver T literally. Tests two and four give Eθ ⪯ T. The substitution clause in this comparison is not restricted to the original values used to choose the instruction types.

## Sixth test. Use a comparison at a whole name

We need a strengthening of [whole-name inversion](2026-12-15-normal-names-for-declarations.md#first-test-invert-whole-names). Work again in any PTS. Take R-valid Δ and Γ. In Δ choose names nᵢ = hᵢ qᵢ with distinct special heads and normal operand lists. Use the grammar with these names as atoms, nonspecial variables, sorts and the ordinary constructors with nonspecial binders. Replace each name by a specified term of Γ, and nonspecial variables by specified images, writing π. As before the grammar is closed under reduction and π preserves reduction, since the names are inert and the map commutes with instantiation at nonspecial binders.

An answer at T for a subject a means some R assignment V to a with T ⪯ V. Assume that every R assignment V to nᵢ is in the grammar and its chosen image has **an answer** at πV. Likewise require the declaration of every nonspecial variable to be in the grammar with an answer at its image for that variable's replacement. Then

    Δ ⊢R m:T with m in the grammar

implies T is in the grammar and πm has an answer at πT in Γ.

Use induction as in whole-name inversion, permitting added local declarations with their literal translations. At a whole name a typing under such declarations is a weakened typing, including the assignment, by strengthening and agreement. Weaken the answer by ordinary weakening of the comparison and R weakening of the typing. No subterm of the name is inspected. Lookup at a new variable is exact. At assignment reduction use left reduction of the comparison. At application the function assignment parses as a product. Use the **actual** translated operand, which has an ordinary assignment compatible with the translated domain by its answer. Ask for the product reply, reduce the assigned product and join at the operand. This gives exactly the comparison on the instantiated codomain. At a sort an answer gives the literal sort by reduction. Hence formations transport, as do their domain sortings for extension. At introduction use the translated formation to obtain the literal sorting of the translated body assignment. Apply the body's comparison to that demand and reduce its assignment to the sorted reply. Introduce using the original rule and lift the continuing comparison by [codomain transport](../formal/FrontierResearch/ResidualCallCod.lean). The original body assignment parses by the body induction, so the introduction product does too. As in the exact proof these inductions use validity at the root and lookup throughout, equivalently closing the ordinary R rules under declaration-preserving weakening. No answer is required for the bare special head of a nonempty name.

### Consequence under Six

Use the mixed tables again. In an R-valid Γ, suppose each declaration x:A in its own prefix has a representation

    Z ⊢N E:s         Eθ ⪯ A

with Z normal and N-valid and θ a list of normal ordinary actuals in that prefix as in the fifth test. It is enough to have the comparison to a reduct of A by right expansion. A sorting of Eθ by R is **not** assumed.

In declaration order supply a new head at the closed normal type ΠZ.Πr:e.E with r unused. This has its R sorting by mixed formation. In the resulting normal telescope Δ use the name

    n = h (θσ) e

where σ replaces the preceding variables by their already constructed names. Since these names are neutral and normal the operands remain normal. The names type ordinarily at Aσ by ordinary substitution, application and conversion. Every R assignment to n reduces from Eθσ by inversion, starting at the written product and preserving the bound through each application. The bound is in the grammar and maps by π to Eθ with the preceding names replaced by their original variables. Hence any such assignment V is in the grammar and πV ⪯ A by left reduction. The variable x at A answers πV. This argument weakens to the final contexts. All actuals and all auxiliary types used in producing a representation can therefore be chosen in the **original** prefix.

Now assume [Six](../research/claims/C103.md#the-equivalences). For any normal m with Γ ⊢D m:T and Γ ⊢D T:s, the same normal subject in Γ has an R assignment convertible to T with an R sorting. Indeed C103 gives such an assignment V for mσ in Δ. Apply the answer version of inversion to both judgments. Thus πV has an R sorting. Use that sorting in the comparison for m and take the resulting sorted assignment. To compare πV with T, join V with Tσ and map the reductions back in the grammar. For normal T the exact R assignment follows directly by C103 condition 4, inversion and reduction to T. In this last assertion a separate sorting of T is unnecessary.

### Construct the representation beneath products

In the fifth test one may form arbitrary products around the constructions, representing first the domain and then the body under the new generic binder. If the actual domain is A and its representation is A′ after interpretation, A′ ⪯ A ensures ordinary context change. Compare the body under the represented domain by ordinary change of context in Fits. Then [lift codomain and domain](2026-12-15-moving-a-product-through-a-call.md#first-test-a-product-can-change-its-domain) in that order. Formation in the generic telescope keeps the original sorts and rule. A field may also be included literally whenever it already has a normal representative with its N sorting and that interpretation. Thus it suffices for each declaration to have a reduct generated by these product and application constructions with the specified leaf data. There is no bound on the number of internal binders or context length. The applications may have arbitrary depth on either side. Each application construction is made at a sorted field.

## Seventh test. A declaration with no independent reduct

Work in ★. The preceding result permits a declaration A such that **every** reduct contains a redex under a binder used by its operator. We need leaf data in the fifth test. A closed term with a normal R proof of its final judgment alone would not automatically give these data after a change of binders.

Take the [application compilation](2026-12-15-applicative-generators.md#sixth-test-translate-every-ordinary-term) of the closed stage T₀ of [C018](../research/claims/C018.md). This yields a closed application tree W:★ by R with W ↠ T₀, using only leaves with N proofs of their assignments and of their assignments' sortings. Use the atoms in that construction before the optional change of application rule. Their displayed product projections use variables and the literal dummy with exact normal intermediate assignments. At type leaves the assignment is ★. All these choices are in ★. W has no normal form. Otherwise by confluence T₀ would have one, and each step to a frame in C018 would force a normal form for the next stage strictly inside the previous one. Indeed the identity holding that next stage occurs as the argument of a fixed variable under a product.

In w:★,t:w put a bar over W by the [paired translation](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/7649cb31f8c915816ed749ef9c59179f6fcdda86/notes/route-a-trace.md#mark-a-whole-judgment). Each binder gains an unused inner binder at w and each application takes one additional argument t. Use the same sort ★ as in [the earlier check](2026-12-15-normal-names-for-declarations.md#eighth-test-independence-alone-does-not-suffice). The translation takes the R sorting to an R sorting. It takes each N proof to an N proof with w,t available. In particular before the extra t at an application the assigned type is an extra product at w over the translation of the old assigned instance. Thus this intermediate type is normal too. No conversion is needed. The new literal t leaves have N assignment w with the required sorting.

Use

    A = Πw:★.Πt:w.bar(W) .

It is closed and R-sorted. For clarity, use the grammar with variables, ★, paired binders, and the two application forms (U V) t and (λd:w.U) t, with d unused. The fields U,V are in the grammar. A principal contraction inside the former application produces the latter form, and a dummy contraction removes that form. Under erasure these steps contract the original redex and leave the erasure unchanged respectively. The grammar is closed under substitution for principal bound variables. A normal reduct would therefore erase to a normal reduct of W, since any redex of the erasure is visible in the absence of dummy redexes. All reducts of the field still have a redex. Every function lambda either binds the dummy or contains that dummy binder, so the redex operator mentions w. Hence no reduct of A passes even independence alone, and the [necessary condition for exact bounds under Six](2026-12-15-normal-names-for-declarations.md#a-restriction-on-all-exact-assignment-bounds-under-six) rules out such bounds.

Yet the two displayed binders can be kept literally in the fifth test. For the application tree in their scope use the translated leaves just verified. This gives the representation of the sixth test, so **under Six** normal judgments recover over x:A. The same argument applies to every such paired application tree with the indicated leaf data, including when no stage has a normal form. This is separate from the [paired control for the head criterion](2026-12-14-head-test-limit.md). That argument uses a fresh sort to reflect losses. Here we use only the grammar for reduction and the forward typing translations.

## Eighth test. What if the result is itself an argument?

When asked for a literal sort the fourth test works. Consider instead an R assignment U of a whole program S. Could we always obtain an answer for its decoding at U, permitting the replacement inside an arbitrary introduction? **Even at End this principle implies historical EP.** Conversely EP gives the answer by ordinary subject reduction, EP on the resulting judgment and [C112](../research/claims/C112.md#the-comparison).

Here is a version with normal generic syntax and a closed supply. Use Ω⁺ for universal EP or ★ separately. Write

    W = r b                 D(W) = Πv:W.e → W
    End(W) = λv:W.λd:e.v    p : H = ΠX:e.X → X
    L:e, r:L → e, b:L, u:W
    S₀ = p D(W) End(W) u e .

Take the generic declarations in order p,L,r,b,u. They have N sortings, S₀ is normal with N assignment W, and W has N sort e. Interpret p by the polymorphic identity i. Take all the other images normal and closed at R assignments convertible to their specialized declarations. Restrict to instances S of S₀ with actual R assignment W after interpretation. The final instruction receives u and the dummy. Its extra operator i D(W) is of the first test. The decoding is the image of u. The question is whether this image has an answer at that W.

Suppose EP fails. Take the closed data of [C096](../research/claims/C096.md#where-the-bad-step-would-be), writing Z for its normal telescope, E for its normal expression of R sort e in Z, Y = ΠZ.E and q = λv:Y.v. Use these images, reusing L,r,b,W for their interpretations,

    L = ΠZ.e          r = λf:L. Y → ΠZ.f Z          b = λZ.E          u = q .

All are closed and normal. The first three have the exact required R typings by mixed formation, introduction and variable application to the telescope in order. The result W = r b has R sort e. Its only step gives the initial arrow A of C096. In particular

    W → A ↠ X ↠ Y → Y ,

where X is the selected domain of C096. Every reduct of W has R sort e. The assignment Y → Y of q is normal and converts to W. The instruction and its assigned product are R-typed at the displayed W. Apply i to D(W) and End(W), then reduce just the first domain of the resulting assignment to Y → Y, apply q and finally e. Thus S has the exact R assignment W.

By C096 there is h:X ⊢R C:e with C[q/h] lacking **every** R-sorted reduct. An answer for q at W would give one at X by left reduction and hence the exact R sort e of C[q/h] by C112 substitution. This is impossible. In fact C[S/h] has R sort e by assignment reduction to X and exact R substitution, but erasing the instruction at that occurrence gives the lost expression. In C096 the occurrence is inside an abstraction. The underlying [C089 target length](../research/claims/C089.md#tests) may exceed any given lower bound.

The same obstruction works without the first operator, with just End(W) q e. One can also start with the empty list and use a Push. Take

    (λP:(Πv:W.e).λk:(Πv:W.P v).k q) (λv:W.e → W) End(W) e .

The body k q has assignment P q with R sort e, using in each application the reduced domain for q. Supply the predicate. The required domain for k reduces to D(W) and the result after End(W) reduces to e → W. The program therefore has assignment W by R and decodes to q. No generic normality is needed for this last variant.

## What remains

This excludes more target declarations under Six, even some whose redex operators necessarily use earlier binders. The assignments needed for the generic construction include literal representatives of the leaves. Applications beneath a dependent lambda returning a term of an arbitrary type do not automatically have such representatives. Whole-program comparison for sorted expressions does not justify erasing a program at an arbitrary argument assignment. Even a normalizing assignment with every reduct sorted would leave the final test open.

Neither historical EP, Six nor the existence of an ordinarily sorted infinite [two-branch display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) is settled. The [printed rule](../research/claims/C001.md) is refuted separately. The decisive question for a more general construction is how to keep the **actual assignment used to introduce the lambda body**, after later applications have supplied the outer variables. The right-to-left order protects application trees until their own last instruction. It does not protect a delivered function from being used again.

These are informal proofs. Independent review checked tests 1–4, 5–6 and 7–8, including the untyped calculation, the product rules at End and the occurrence beneath the lambda. The paired reduction grammar and the weaker comparison hypotheses are explicit following review. No kernel claim is made.
