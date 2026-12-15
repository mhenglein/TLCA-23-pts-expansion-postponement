# Recurring arguments in a failed typing

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7749455508) · [Problem](../research/problem.md)

**Conditional result.** Historical EP failure in any specification forces a path through saved assignments on finite code. Infinitely many individual arguments must each be used infinitely often, with uses that cannot all be removed even from the ordinary subjects. In a minimum counterexample, [each later loss](#eighth-test-find-such-a-change-behind-every-lost-return) also requires a change at an actual argument with an R-sorted matching product and a [uniform bound on exposing a call](#a-call-forced-within-a-bounded-number-of-rounds). Whether these two descriptions can be made to pick out the same arguments is open.

## Plan before investigation

Can a failure of historical expansion postponement itself force [recurring arguments](2026-12-15-which-supplies-can-reach-a-later-probe.md)? Use [C017](../research/claims/C017.md) to retain lambda body assignments and [C081](../research/claims/C081.md) for the requirement of a genuine failure. Test movement of head computation past an application which is still a redex, loss of an old argument under an arbitrary reduction, and several arguments which may be omitted individually. Try to recover the typing by leaving such arguments open. Check [C018](../research/claims/C018.md), [the obstruction to always retaining assignments](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#first-test-an-unrestricted-bound-fails), [C089](../research/claims/C089.md) with all its local arguments and [the paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. Start with a genuine failure

Work in **any** pure type system. Write D for ordinary typing, R for reduction-only typing, ↠ for compatible beta reduction and ≡ for conversion. A loss at m:T in Γ means

* Γ is R-valid and Γ ⊢D m:T,
* there are no m ↠ m′ and T ↠ T′ with Γ ⊢R m′:T′.

A failure of historical EP in this specification gives such a loss at a sort. Use the [completeness trap of C081](../research/claims/C081.md#main-proof) and its coverage theorem to get a request all of whose reducts are members of that trap. Each has the same R-valid context and no R sorting at the requested sort. Conversely EP would give the required R answer already on the original subject. For a sort T = q the assignment cannot change. Loss at q need not exclude a different sort. No functionality assumption is made.

Use decorated syntax with one extra field at each lambda. Write λx:A.b⟨B⟩ where x is bound in both b and B. At introduction store the actual assignment B of b, with the ordinary formation proof of Πx:A.B. Give A,b,B their decorations recursively, ignoring conversions of the whole lambda after introduction. Decorate products and applications by the components of their rules. All comparisons in typing use the **plain erasures** of the decorations, including lambda domains but discarding saved returns. This is the [Tag judgment](../formal/FrontierResearch/Decoration.lean#L10-L24) of C017 with its binary annotation written on the lambda itself. We use no separate projection step. Contexts and conclusions use ordinary types. A decoration can support more than one derivation.

Reduce everywhere, including in saved returns. An applied lambda substitutes its argument in the body with all decorations, discarding the lambda's own domain and saved return. A reduction erases to a plain reduction, possibly empty. We will use these facts.

* Every D proof admits a decoration. Any plain subject reduction lifts from any such decoration.
* Decorated reduction preserves typing at the old ordinary assignment, even for reductions of a saved return. A change of a declaration to a reduct transports decorated proofs of unchanged subjects in the extension.
* Decorated reduction is confluent and iterated complete developments are cofinal.

For the first two, the [construction and substitution argument](../research/claims/C017.md#following-ordinary-reductions) works with this notation. In particular a change of declaration uses ordinary conversion back to the old sorted declaration at lookup and lifting over later binders. At a decorated beta step convert the argument to the written domain by ordinary generation, product injectivity and the sorting of the annotation. Substitute in the decorated body. Convert the result back using the instantiated codomain comparison and its ordinary sorting by product generation and substitution. At a step inside the saved B use the induction at its sort, then convert b to the new erasure using that sorting, retaining b's decoration. Introduce again with the same rule and convert the new product assignment back to the old sorted product. At a step inside b keep the old saved B. At a change of domain transport both b and B. For the other constructors use the component inductions, including conversion back to the old instantiated return at an argument change. At atoms one may use the ordinary lookup or sort judgment with its final conversions. This uses ordinary subject reduction and correctness of types only.

For the third fact take parallel reduction with the extra lambda congruence component for B. Simultaneous parallel substitution follows by induction, lifting in b and B and composing substitutions at root contraction. Write δ for the round contracting every initially present redex. At a contracted root δ uses only the developments of the body and operand. Every parallel reduct reduces in parallel to δ of the source, by the usual triangle proof. At a retained application with an initial redex contract it with the parallel reductions of those two components. If contracted already, apply parallel substitution. Otherwise use congruence, including at a newly created redex. Each parallel step is a compatible path, and the diamond gives confluence. As in [the development bound](../formal/FrontierResearch/Delay.lean#L6-L21), δ is monotone for reduction by applying the triangle twice to a parallel step. Induction on n now shows that δⁿ gets below every n-round path. One can add identity rounds.

### A loss can always enter another saved field

At a loss with **any** supporting decoration, descend in the written decorated syntax through ordinary children, to a lambda, then enter its saved return. In this field there is a decorated reduct giving a new loss at a literal sort in the extended context. No reduction in the starting syntax is needed on the way to the selected field.

Here is the precise choice argument. Call availability of m′,T′ above an answer. Strip final ordinary conversions by confluence, since an answer at a convertible type gives one at the requested type by reducing the returned assignment to a join. At a sort or variable ordinary generation in an R-valid context gives an answer, including through final conversions. At an application, answers at both premises suffice. Join the reduced domain with the argument assignment and reduce just that domain on the function. Apply and use compatibility with substitution in both the returned codomain and the argument. Thus go to a failing child. At a product or lambda try the domain A:p first. If successful let A′ be a reply with R sort p. Continue in the R-valid extension by x:A′, changing the declaration as above. At the product an answer for the codomain suffices. Hence if necessary move down to the codomain. At a lambda use the body b:B in this extension. If it has no answer descend into b. Otherwise take b ↠ b′ and B ↠ C with b′:C in R.

In the last case C:q is a loss, where q is the formation sort of B in the stored proof. Indeed an R sorting at q of a reduct V of C would let one reduce the assignment of b′ to V, form Πx:A′.V by the very same product rule and introduce. This gives an answer, a contradiction. Lift B ↠ C to the saved field and use the transported ordinary sorting to get the decorated loss. All earlier moves except this last one were strict descents in the existing syntax. This proves the assertion and permits unbounded iteration with strictly increasing context lengths. One may go to **any further decorated reduct** of the new loss before repeating. This argument uses no subject reduction for R.

## Second test. Read the whole path on finite code

Take any chosen infinite sequence of losses from test one. Its successive decorated transitions use descent through a nonempty word of child choices ending in a saved field, followed by a compatible reduction there. There are no saved-field choices earlier in that same word. The reductions can be long and arbitrary.

**Factorization.** If D ↠ E in decorated syntax, D can make finitely many weak-head steps, possibly zero, to the outer constructor of E with the corresponding children reducing to those of E. This includes an **application** at E. One may stop just before a head beta step. At an atom require that same atom.

For clarity, extend [the head simulation](../formal/FrontierResearch/WeakHead.lean#L36-L104) to keep all fields. Define D S E inductively by equal atoms, matching constructors with S on all respective children, and the clause D →ₕ F with F S E. A weak-head step →ₕ contracts a beta pair at the root or in successive function positions only. There is no rule for going under a constructor in a head step.

* S is reflexive, implies reduction and is stable under simultaneous substitution of S-related expressions. Induct on the witness, using renaming on passing a binder and stability of a head step under substitution.
* If f S (λx:A.b⟨B⟩) and a S v then f a S b[v/x]. Strip the leading head steps in f, lifting them to function position, then use the head clause for the final beta and the substitution lemma on the body.
* Postcomposing S by a parallel reduction gives S. Induct on S. Reattach a leading head step in the head clause. At a constructor with parallel congruence use the respective inductions. At a parallel root contraction from an application use the inductions on the function and argument with their parallel developments. For the function use lambda congruence with the specified parallel change in its body. Now use the preceding bullet.

Thus every reduction gives S. Strip just the leading head clauses for the assertion. The proof needs neither a head normal form at E nor normalization of the saved fields.

### How to restart

Keep a current term D with D ↠ E, where E is the actual decorated loss. Follow its chosen word. At each child choice use factorization to obtain that constructor by head steps in the current term, take the specified child and retain the residual reduction between children. After the last selection we have a term reducing to the saved field in E and hence to the **next** decorated loss. Start again. Call the positions at these boundaries cuts. At the initial cut D may be E. The construction also permits replacing E by a further decorated reduct at any cut. Choose the next word afresh in that case. The actual lost judgments always keep the R-valid contexts built in test one.

There is no assertion that D itself is a loss, or that a head election in D preserves an R assignment. The contexts on the unreduced side may have unreduced declarations. The simulation uses only the raw binding scopes with fresh variables at selections. It traverses ordinary code and stored returns on exactly the same footing. In particular a beta step substitutes also into every retained saved return.

## Third test. Repeated visits force repeated consumption

Represent the starting decoration by its finite tree of positions. Each closure consists of one such position and the environment referring to earlier supplied arguments or fresh variables. At an application push the operand with its own environment and enter the operator. At a lambda with a pending operand a head step pops that operand, saving it for the binder, and proceeds to the body. A lookup of the parameter goes to its stored closure with its original environment. Keep aliases. Consecutive lookups terminate since the reference edges go to earlier values. A single assignment at a pop will be called a supply. A reference to a retained binder, with no value, is never followed.

The expanded state is the current expression with the pending operands applied in order. To select an application child when there are pending operands, keep the function prefix by dropping the **last** operand, or enter that last operand and discard the prefix and all remaining operands. With an empty stack use the actual children of the current node after any required lookups. At lambda and product selection start the child with an empty stack, retaining the new variable if bound there. Do not enter the saved return in a beta step. Enter it only when selected. These instructions realize all the paths in test two, by substitution composition. Force lookups only for the next head step or selection, never to expand a part being discarded.

**Recurrence.** On such an infinite path, after any cut there is a supply made later and looked up infinitely often. Indeed some position in the finite starting code must be entered infinitely often, since every transition enters another saved field. Take such a position of least depth. Entries from the syntax above it are finite. These include descent through a pending operand chosen at an application, since each such push is used at most once by that choice and the enclosing application is at smaller depth. A function selection dropping a pending operand simply keeps the current position, without entering new code. Thus there must be infinitely many lookups to the chosen position. Only finitely many pushes, hence finitely many pops, could have assigned that operand. One pop serves infinitely often. Restart with the finite expanded term at any cut. This deletes only earlier lookups, and the later pops and lookups to them are unchanged. This is the [finite position argument](2026-12-15-which-supplies-can-reach-a-later-probe.md#fourth-test-one-individual-supply-must-serve-unboundedly-many-stages) with applications as possible selection sites. There are infinitely many distinct recurrent supplies, including infinitely many at one pair of written positions.

### Ruling out a visit to code which is thrown away

Use a shortest total number of head beta steps **within each transition**, for the selected word and the condition of reducing to the new loss. The construction of test two allows this choice. To fix the intermediate obligations one may require each selected source child to reduce to the corresponding child on the target path.

Consider any lookup which will be used again, meaning that same supply will be looked up again. It has a pending stack, since the saved closure predates the supply and cannot reach it alone. To use it again the path must reenter code from this stack. In particular before entering a binder with an empty stack it must either consume an operand of this stack or select one as an application child.

There cannot first be a selection of one of these operands without consuming any of them. Until that selection, drops of later operands are function choices on the existing outer applications. No other selection is possible with this stack still pending except entry into an operand. Reentering the selected operand gives it unchanged, regardless of steps in the earlier operator. If there was any such head step, omit those steps and do the same function choices and operand selection immediately. All intermediate prefix reductions to the specified targets remain possible by composition, now reducing inside the prefix. This contradicts shortest length. If there were no steps, no lookup was needed in the first place, since the stack already realizes the outer applications. The same argument applies if the next use is beyond the current transition, since the final saved-field choice needs an empty stack.

Consequently the **same value** must reach a lambda at each recurring lookup and consume an operand. Its head steps before that consumption are those on the value itself, with pending arguments. This excludes a permanently neutral value even though arbitrary compatible reductions were used in choosing the original losses.

## Fourth test. Can several old supplies be omitted together?

First a raw lemma. Work with ordinary syntax, or with the additional return fields above. Let M be a finite expression with a finite list I of designated free variables. For each i in I suppose that **after replacing every other designated variable**, M has a reduct omitting i. Use a possibly different substitution in each test. The variable i itself, and nondesignated free variables, stay fixed. The images need not be typed and can even contain i. Then M has a reduct omitting **all** of I while keeping every variable open throughout. In fact if all the tests take at most n parallel rounds, δⁿ M omits I.

This statement differs from confluence applied to erasures all starting with the same term. Here each reduction can make essential use of redexes introduced by its own substitution.

### Proof by looking outside variable spines

For a set J of free names compare D to E by matching constructors recursively, with one extra clause. An entire spine headed by a variable in J on the left may match **anything** on the right. Include the bare variable. Lift past binders, keeping their fresh names outside J. This relation holds between M and any instance changing just J. It persists under substitution of related expressions for a fresh binder, by induction. A spine in the extra clause keeps its head. A variable not in J uses the supplied comparison.

The relation is preserved by taking one complete development on both sides. Use induction on the comparison. An exceptional spine stays exceptional. At an application with literal lambda operator on the left the right operator must also be a lambda. Use the comparison for both developed bodies and operands and the substitution property. When only the right operator is a lambda the left operator must be an exceptional spine, so the entire left application stays exceptional. The remaining cases are structural. The saved return of a lambda participates in congruence, but drops out at contraction just as before.

Suppose δⁿ M still has a designated occurrence. Starting from the root follow a path to such an occurrence until first encountering a spine headed by a designated variable, possibly at that occurrence itself. Let its head name be i. The comparison to the development of test i has exceptional set I minus i. Thus the whole path to this spine and along it to i is forced on the right. But the test development has no i by cofinality and the fact that reduction cannot introduce a free name. This proves the bound. Take a common finite n for the initial assertion.

### Application to the reference graph

At a cut the current closure is finite, including its acyclic references. Open any set I of earlier pops, stopping at a reference to one of them and writing a new free name there. Fully expand everything else. If J ⊆ I, filling just I minus J with the values expanded up to J gives the expression opened at J. This follows by induction on the time of each reference. In particular a value may itself refer to a name which remains open. The expansion identity commutes with dropping the saved fields.

Call an earlier pop removable at this cut if opening **only it** gives a term with a reduct omitting its new name. Distinguish two tests, with all decorations present and after dropping the saved fields. One may simultaneously open all pops passing the first test and reach a decorated reduct avoiding their names. One may simultaneously open all passing the second and reach a plain reduct avoiding their names, before using any of their definitions. Apply the lemma to the fully opened expression in each case. There are only finitely many earlier pops at a given cut. Irrelevant earlier pops automatically pass both tests. The second set includes the first, by erasure of a decorated reduction.

No typing of any reduct **omitting names** was required. In particular this is not the [joint omission problem with R sortings](2026-12-15-omitting-a-finite-family-of-binders.md).

## Fifth test. References in ordinary syntax

The preceding argument about recurrence would allow a recurring reference to be removable in the ordinary subject at **every cut**. We can exclude this. We will make two choices simultaneously.

1. At a cut, permanently stop looking up all earlier pops removable in decorated syntax.
2. Until the next cut, avoid even a **particular occurrence** of a reference in the ordinary subject if replacing just that copy by a fresh variable permits a plain reduct omitting that variable. Check each copy with every other reference fully expanded.

A copy in the second instruction is a reference reached while expanding the current closure, with the value written at that address after expansion. Two copies of identical text in different places count separately. For the test keep the new variable through any subsequent copying. The images of these references predate the cut and are independent of the local binders inside the current code. This makes the test a capture-free substitution test even below such binders.

### Keep two lists of names

At a cut let D be the fully expanded decoration and E the current genuine decorated loss. Keep a set of permanently withheld old references. The invariant is that opening all of them at the current cut still gives a term reducing to E, which contains none of the new names. This holds initially with the empty set.

Enlarge the permanent set to Z consisting of all earlier pops individually removable in decorated syntax at the current cut. The old set is included, since supplying all but one of its names still gives the same E after reduction. Let D_Z be the decoration opened at Z. By test four it has a reduct without Z. Filling Z shows that reduct is also below D. Join it with E and replace E by the resulting further decorated loss, so D_Z ↠ E again.

Now in the expansion up to Z, consider all ordinary occurrences of earlier references passing the second test above, ignoring occurrences already inside a withheld image. Select the outermost such occurrences, using the first reference in case of aliases at the same address. Give each a separate temporary name. This is a disjoint finite selection. Write V for D_Z with these further holes, I for the temporary names and ρ for their images expanded up to Z. Thus Vρ = D_Z. No temporary name occurs in an image.

The ordinary erasure |V| has a reduct avoiding both Z and I. For an individual temporary name fill the other temporary holes and the Z holes to get the single-copy test on D. This works even if a Z reference lies inside the value removed at the tested occurrence. For an individual permanent name, fill the temporary holes with their values opened up to that one name, and give the other permanent names their values opened up to that one name. The result is the original test at that one pop. In either case, composition of reference expansion gives the required substitution on the common source. Apply test four to the union of names. In this construction temporary holes were selected only outside permanently withheld references, so expanding a permanent reference cannot be required to **introduce** a temporary hole.

Lift this ordinary reduction on |V| to a decorated reduction V ↠ V′. Its erasure omits the names, but saved fields of V′ may still use them. Join V′ρ and E below Vρ. Replace E again by that further loss, giving V′ρ ↠ E. It would be incorrect to assert V′ ↠ E at this point.

### Delay just the fillings which are confined to saved fields

Here is a relative form of the factorization in test two. Use a fixed substitution ρ on temporary names I with no temporary names in its images. Leave all other names unchanged. Define Sρ as S except for the following rules.

* At matching ordinary variables require that the name is outside I.
* At corresponding lambdas compare domains and bodies by Sρ. For the two saved fields F and G require only Fρ ↠ G. Lift ρ past the binder.

This relation implies reduction **after** applying ρ on the left. It is stable under substitution of Sρ-related expressions for a fresh binder. At the special comparison of saved fields use substitution of the resulting related reductions, since each left image supplied by ρ reduces to the corresponding right image. Use freshness of the binder for ρ. Consequently the proof of stability under postcomposition by parallel reduction in test two still works. At a retained lambda use transitivity in the extra field. A root contraction ignores that field.

We have V Sρ (V′ρ). Indeed use V S V′. Strip leading head steps on the left as usual and induct on this comparison. On the right ρ changes no ordinary variable because |V′| omits I. At a saved field we have F ↠ G before the change, so Fρ ↠ Gρ. Postcompose by the reduction to E to get V Sρ E.

Proceed to the next selected return **with all of Z and I open**. Before its selection we only need comparisons at ordinary children, where Sρ provides the required head steps and continuing comparisons. No new free name can be forced at a head. A new variable with a stack cannot consume an argument, and inspecting a bare variable cannot lead down to a saved field. The head matching a constructor on the path can therefore be obtained without inspecting a withheld image. At the final saved child Sρ gives the remaining reduction with **only I supplied**. Selecting that field ends the transition **before doing any lookup in it**. Supply I at this cut. This yields the next cut expression opened at Z and reducing to the selected field, thus also to its new decorated loss.

The path just constructed can be followed with the original closures, recording the pops as before. Expanding the temporarily or permanently withheld names along the prescribed steps changes no head beta step or selected constructor. A temporary occurrence is followed with its own origin even if copied. The temporary restriction can be dropped after this transition. In particular no permanent reference, nor a copy below a temporary stop, had to be inspected to find the next field. Choose a shortest path on the open side as in test three, requiring its ordinary choices to maintain Sρ and the stated reduction at the last field. The shortcut proof still works, because Sρ is closed under prefixing a head step and under prefixing those steps in a function prefix by matching applications. Equivalently choose the minimum for just the word, the outer constructors on it and the promised reduction at the final field. Skipping an unused computation leaves those constructors and that last field available.

### What this forces

There is an infinite path from every decorated loss as in test three with both properties below.

* Every pop used infinitely often is indispensable in the **decorated** expression at every cut after its introduction. Opening it alone leaves its name in every decorated reduct.
* For each such pop, at infinitely many cuts there is an ordinary position where withholding just **one occurrence** of its value leaves the fresh name in every plain reduct. Indeed take a later transition that looks it up. With only old references expanded, each such lookup has an origin at the cut. No ordinary lookup in a transition can have come solely from a saved field at its start. The head steps use only ordinary bodies and the path reaches its first saved field at the end. The particular copy could not have been avoided by the second instruction, so passes the stated necessity test.

This gives an essential use in the actual syntax **above a lost reduct**, not necessarily in that reduct itself. It says nothing so far about typing the result of withholding the copy. Compare the stronger open failure for the [special head displays](2026-12-15-which-supplies-can-reach-a-later-probe.md#seventh-test-preserve-the-individual-uses-under-all-open-reductions).

## Sixth test. What typings do the repeated pieces have?

There is an important qualification in passing from an untyped path to a typing assertion. For the next statement **label** each original lambda by its position and the triple of its introduction rule. Keep these labels unchanged in copies and compatible reductions. Require that a supporting decorated typing use that triple at the lambda. The subject typing argument of test one preserves this additional condition, since every retained lambda uses precisely the old product rule. In particular in nonfunctional systems the choice of the sort of a saved return travels with its code. Factorization and omission work verbatim with labels matched in constructor comparisons.

Start the path with a decorated, ordinarily typed D₀ reducing to the decorated loss E₀ with that same typing after reduction. The erasures are typed in the same R-valid context Γ₀. Use tests two to five with this initial reduction. Let Γᵢ be the genuine context at cut i, with the declarations already chosen on the loss side of test one.

**Origin of a request.** At every positive cut, for one of the finitely many original saved returns B, in its original source context Δ, with its original formation sort q, we have

    Δ ⊢D B:q
    Γᵢ ⊢D σ:Δ
    Dᵢ = Bσ                 Dᵢ ↠ Eᵢ
    Γᵢ ⊢D Eᵢ:q              Eᵢ has no reduct of R sort q in Γᵢ .

Here the equality is for the fully expanded decorated syntax, with consistent fresh naming. Typings use erasures. A map to Δ assigns each variable its substituted declaration, in ordinary typing in Γᵢ. The last variable of Δ, bound at the selected lambda, goes to the newest variable of Γᵢ. In particular some **one** B and q have such requests with arbitrarily long target contexts.

To see this, retain the original derivations at code positions and the substitution for the enclosing variables of each position on the stack and in the current closure. Begin with the identity on Γ₀. Check the machine with all its images supplied, even where test five reads only the open code.

* For an application push, both component closures inherit the environment. The current term followed by its pending stack is ordinarily well typed. It has a derivation using the original local derivation with the environment supplied, up to final conversions at the current term. Keep also the typings giving the successive applications. These can be chosen at a push by first stripping final conversions down to that original application. They can be trimmed or discarded at application selection. An operand retains its own original derivation followed by any conversions at the operand.
* Lookup of a supplied variable uses the derivation for the image, converted to the required declaration. At a pop the pending first actual has a type convertible to the written lambda domain under its environment. This follows from the application typing, the lambda introduction and product injectivity. That domain has an ordinary sorting by the substituted introduction proof, so the original derivation of the actual can be converted to this domain. This gives the new map for the body. The remaining stack still applies by ordinary conversion of the substituted codomain as at root beta in test one. Ordinary conversions at a variable use do not require the actual's original derivation to be changed internally.
* When retaining a binder, its current domain L reduces to the corresponding domain A on the side of the loss, by constructor matching and filling all withheld images. For the body or codomain the actual context is extended by x:A′ with A ↠ A′. Weaken all older maps. The new variable can be assigned L by ordinary conversion, since L has its original ordinary sorting under the map and L ↠ A′. This gives the required extension, also for selecting a saved field. For a selection of the domain itself there is no extension.

These checks keep each current position at its original typing followed, when necessary, by ordinary conversions. In particular we do not appeal to uniqueness of assignments of an operand. A conversion back to the old type after beta or to a substituted declaration at lookup has the usual ordinary sorting of its target. In the case of the assignment of an applied lambda, the target sorting follows by substitution from the product used to apply it. All comparisons are on plain erasures. The selection of the saved field occurs with empty stack and gives exactly the displayed map and equality. The matched label on the loss side forces the same q, as claimed.

### Starting with reduction-only proofs

In the universal question use Ω⁺. Separately one can run the same argument for ★ and its own question. If historical EP fails, there are initial data for which **all the original B:q are R judgments in their original R-valid scopes**, and each pushed operand has an original R assignment as well.

Use [C089 Seven](../research/claims/C089.md#tests) at any prescribed target length lower bound. Take

    D₀ = (λZ.E) σ          E₀ = E(σ).

The actuals for the local suffix are the unchanged variables of Γ₀ at their convertible declarations. E₀ is the normal k (λd:e.g e) without any R typing. This gives a loss at e. Use R proofs of the abstraction and actuals. The abstraction has assignment ΠZ.e by e:e and the rules (p,e,e). The applications are typed at the successive instantiated products by joining **only** the current domain with the available actual assignment in R. The head contractions also work on decorations. One may choose the supporting decoration for E₀ by these contractions.

To decorate from such R proofs, invert structural rules and assignment reductions, and at each introduction take the R sorting of the actual product at introduction. Product inversion supplies the R domain and return sortings with the stated rule. Descend recursively through those proofs and the body proof. Weakening just lifts the choices. This terminates by the given finite proofs, using the formation premises inside the product sorting. Each assignment reduction is supported in ordinary typing by soundness, ordinary correctness of types and subject reduction for the assignment. A bare unsorted sort cannot undergo a nontrivial reduction. Thus each original position has the required R origin, including positions inside other saved fields. These proofs can all be taken in the original full ambient context, after weakening closed pieces.

There is also a closed choice. In [C092](../research/claims/C092.md#the-more-restrictive-test) take D₀ to be the original R-typed closed test M and lift the path to a permanently lost development for E₀. The local suffix now occurs under products and its length remains unrestricted. This does not require a failure at round six or failure of the closed-only case of C089.

This leaves the dependent-domain problem visible. Each actual environment has ordinary proofs at its substituted declarations and is built using only the indicated finite R code. That does **not** give R proofs at those declarations. Even an exact R substitution in B would just sort Bσ, while the loss Eᵢ can be **strictly below** Bσ. There is no bound on the length of the local suffix in Seven, or on the number of extra declarations accumulated before visiting B again.

## Seventh test. Can a cut lose its sort if all the images pass the argument tests?

We need to track declarations together, with their **specified** sorts. Here is the general fact we will use. In a fixed R-valid Γ take a finite list of declarations Δ followed by a subject m with requested assignment T. Specify for each declaration a sort p in its preceding context. Say that the list and request recover together if, after **any** reductions in the separate declarations and in m, one can reduce those components further to Δ′,m′ with

* each declaration of Δ′ R-sorted at its specified sort in the preceding context starting from Γ,
* Γ,Δ′ ⊢R m′:T′ for some T ↠ T′.

The assignment can be requested reduced too, by joining the reported assignment with that request. No bound on Δ, including zero. When Δ is empty this is H(m,T) of [the moving argument proof](2026-12-15-reducing-the-argument-of-a-marked-call.md#first-test-ask-both-sides-again). Use J(a,A) from there. It requires that after every reduction of a there be a further R reply c:W below A satisfying Ready, LastCall.Fits or SortInputs.Fits, with the test on the **reply**. Both H and J are invariant under conversion of the assignment, by joining at the reply. Each test persists on reducing W.

**Supply lemma.** Suppose x:A,Δ and m:T recover together in Γ. If J(a,A) holds in Γ then Δ[a] and m[a]:T[a] recover together there. The sorts stay exactly the specified ones.

Here are details to account for the dependencies. Use F(c,z) from [the development comparison](2026-12-15-reducing-the-argument-of-a-marked-call.md#second-test-compare-one-development), which substitutes c at marked x and performs the exposed marked calls from inside out. On the list of components z consisting of the remaining declarations and m use F componentwise, lifting over intervening declarations. Let δ denote a complete development, also componentwise. Given **any** reducts u of a and v of that list, choose a J reply c:W after u. Request recovery in the original list after A ↠ W and the reductions to v. Obtain x:K, then fully R-sorted declarations with last subject assigned E below T. Denote the resulting list after x by z. We have W ↠ K and Γ ⊢R c:K, with the chosen test still holding and K R-sorted.

Translate this **whole reply**. Use the same c and the same test at all declarations and at the subject. Start the marked environment by the appropriate single-variable theorem. At each declaration the typing translation gives its translated declaration at the very same sort. Use the environment extension lemma, fixing the new variable, and continue. See [Ready](../formal/FrontierResearch/NormalReturnTyping.lean), [LastCall](../formal/FrontierResearch/LastCallTyping.lean) and [SortInputs](../formal/FrontierResearch/SortInputsTyping.lean), in the last case using Output.sort. At the final subject the translated assignment is at or below F(c,E), hence below T[a] by E ↞ T, a ↠ c and the translation reduction. All these judgments are in the same translated telescope. Also, on every component,

    δ(F(c,z)) ↠ F(δc,δz).

In the comparison, unmarked local variables are unchanged, and the ordinary map on their **untranslated** declarations is just substitution by c at x with these variables kept. In particular for ordinary typing needed in the development comparison they have declarations with c supplied by plain substitution. That comparison does not require conversion of R typings between plain and translated declarations.

As in [the finite-round induction](2026-12-15-reducing-the-argument-of-a-marked-call.md#third-test-how-to-pay-for-an-arbitrary-request), δⁿ(F(u,v)) always has a further such simultaneous R reply below T[a]. At zero take the translated reply, using monotonicity in both arguments. At n+1 first move to δⁿ⁺¹(F(c,z)) by monotonicity, use the comparison and apply the induction to δc,δz. For an arbitrary request after substitution take a common parallel bound on the components, using identity rounds as needed. The development bound and monotonicity from plain substitution to F finish the proof.

### A call forced within a bounded number of rounds

Suppose x:A,Δ and m:T recover together but supplying a loses that property. Suppose only H(a,A), without J. There is a **single component** t among the declarations of Δ and m, and a positive integer n such that

    for every t ↠ v, some δʲv with 0 ≤ j < n contains an application x u.

Count calls anywhere, including in annotations. This is a bound depending on the particular failure. The statement does not include T or A among the possible components.

Indeed take for n the maximum number of parallel steps needed in any component of a failed request from the supplied list. If the assertion at this n fails for each component, independently choose a reduct v of each that has no such call in its first n stages. In this paragraph v denotes their list. For any expression w with no such call,

    δ(w[b/x]) = (δw)[δb/x]

for arbitrary b. Induct on w. An original redex uses substitution composition. A new redex at an original application would require its operator to be x. Lift through all binders. Thus δⁿ(v[a]) = (δⁿv)[δⁿa], including the case n = 0. By the development bound and monotonicity the failed request reduces to this list.

Take an H reply c:W after δⁿa. Recover the original list after reducing A to W and the remaining components to δⁿv. The new declaration x:K has W ↠ K, so exact R substitution of c works throughout, using the actual later declarations chosen by recovery. It gives an answer below T[a], contradicting failure. This proves the bound and also excludes n = 0.

In particular x occurs in **every** reduct of that component since development cannot restore an absent free name. It must be persistently possible to **call** the variable there. This lemma does not say that the same call persists or that this component by itself is a failing request.

## Eighth test. Find such a change behind every lost return

This version works in **any one failing specification**. It uses a different choice of finite starting code from test six's R origin construction. Minimize the size of the decorated subject among ordinary judgments m:T in R-valid contexts Γ₀ with H(m,T) false. Count the whole tree including saved fields, one node per constructor, with no charge for Γ₀ or T. A candidate exists by test one. Choose a reduct of m with no possible answer below T, lift to the decoration and use that loss as E₀. Use the full minimizing code for D₀. Thus each proper original subterm with its own decorations handles **every** assignment at which those decorations admit an ordinary derivation in **any** R-valid context.

For orientation, the minimum is attained at an application. Atoms handle immediately. At a product choose a domain reply below the requested reduct and use minimality for the original codomain after changing that declaration. At a lambda do the same and obtain a reply for the body below its requested reduct. Request recovery for the original saved return at its formation sort **after** reducing it to the returned assignment. This too uses minimality under the changed declaration. Reduce the body assignment further to that sorted answer, then introduce. Both product and lambda arguments survive final ordinary conversions by confluence. In contrast, after a root contraction an application cannot simply reuse its component replies.

Fix any positive cut, with the data of test six in Γᵢ. Consider the source B:q in its original scope. The scope consists of Γ₀ and the telescope of enclosing binders including the final retained one. Weaken the original judgment to allow the extra ambient variables of Γᵢ **before** that telescope. Use fresh names for all the formal binders. The telescope together with B:q recovers in Γᵢ. Indeed each original declaration and B belongs to a proper subtree of the minimizing code. Recover them in order, changing each declaration to its reply before the next use of minimality. All contexts at the time of each request are R-valid. The original decorations continue to type by ordinary change of declaration. The same proof works for each original operand position with its original assignment and the telescope enclosing that position.

Specialize the telescope one variable at a time, oldest first, using the actual expanded images from the closure. At the end recovery fails, since H(Bσ,q) is false. Thus there is a **first** installation x ↦ a at which joint recovery fails. Just before it, write A for the current declaration of x and p for its specified sort. All the installed images are in Γᵢ and do not depend on the fresh formal variables. We have Γᵢ ⊢D a:A by test six. If H(a,A) fails, this image cannot be a retained variable, since its declaration in Γᵢ is convertible to A and lookup plus reduction handles it. It is an operand at an earlier pop, with an original assignment whose instance is convertible to A. Hence the fully supplied request for **that operand** also fails H. Start again with its own generic telescope and assignment, still in Γᵢ. The same recovery and first-installation arguments apply. This recursion terminates, since the operand closure contains references only to strictly earlier supplies. Aliases can be traversed in the same order.

At the final installation we have all of the following.

1. **H(a,A) holds but J(a,A) fails**, by the supply lemma. It is an actual pop, since a retained variable also passes Ready. Its value may depend on other pops.
2. **H(A,p) holds.** Ask for the declaration in the joint recovery before this installation. In particular the argument and its declaration can be made to agree at an R-sorted product, arbitrarily far down both reductions.
3. A remaining declaration or the final subject has the uniform call property of test seven at x. The current remaining telescope and subject are instances of the indicated original code with just the earlier parameters supplied. The *whole* remaining request fails recovery after supplying a.

For the product assertion, failure of J supplies a reduct of a below which no passing reply is possible. Join it with any requested reduct and use H(a,A). The reply c:W must be a literal lambda, since every non-lambda passes Ready. Invert the lambda proof to see that W is a product. Join W with any requested reduct of A and use H(A,p) there. Reduce the assignment of c accordingly. This gives c:K and K:p in R at a common later product K. It cannot give a passing reply, by the choice of cone. The failure of recovery after installation persists for these changed actuals by confluence, since the invariant requires an answer after **every** reduction. Changing A to K before installation also preserves the positive recovery, by prefixing the request. At this point the residual question has exact R agreement on the current argument and its type, including the type's sort, with the entire remaining dependent telescope still present.

### What this does and does not connect

At **every** positive cut one can trace a failure to such an installation in the finite code. The intervening contexts are the actual Γᵢ and grow without bound. This trace uses the environment dependencies, including those in declarations. It may come back to one old pop at many cuts. Tests three and five, on the other hand, produce infinitely many distinct pops actually consumed infinitely often. They do not identify those pops with the ones isolated here. Identification cannot be inferred merely from agreement of the original code positions.

## Controls and status

* In [C018](../research/claims/C018.md#why-no-choice-works) a saved return of an identity can be unfolded to a product with another identity as argument to a variable. This gives an infinite descent choosing saved returns, including in decorations of R proofs. Test one does **not** allow continuing merely because that reduct is available. At a loss the reply for the body has to leave no way to sort its assignment at q even after further reduction. For the direct proof at the displayed starting identity one can use the declared type immediately. Mere infinite recurrence cannot certify a failure.
* The [paired-binder countertest](2026-12-14-head-test-limit.md) obstructs finding the special two-branch display in every loss. Its conditional construction now uses the later loss of C092. The path of tests one to five would apply to the encoded loss too, since no product display was prescribed. The dummy variables are unused and do not supply recurrent head lookups.
* The [single-argument criterion](../research/claims/C013.md) already leaves later reducts undecided at an exact R match. Test eight obtains such matches in the history of **each** later lost return, with exact sorts and a bounded window in which a parameter call is inevitable. This is a necessary condition. The argument does not recover joint typing after the indicated installation and it does not give a term satisfying the two-branch test.

**Historical EP is open.** Independent review checked the choice of losses, finite-code path, omission and relative factorization, the source typings, and the recovery argument. These are ordinary arguments, with the kernel check below confined to the raw comparison. They do not use the [refuted printed rule](../research/claims/C001.md). The open problem concerns compatible reducts of both the argument and the result of following its dependent codomain.

**Next question.** Can the first failed installation be chosen to use a pop that is consumed again, or can recovery be proved when all such changes depend on finitely many old values?

## Check on the joint omission argument

Lean 4.33.1 through stdin from `formal/` at 3d92ee3. In this raw check designated free names are represented by distinct rigid sort symbols, disjoint from the existing sorts, e.g. in a sum. This is only a representation for **untyped** substitution and reduction. De Bruijn variables are still used for bound names. Replacing free names by these constants commutes with instantiation, by induction with lifting under the two binders, and therefore with parallel reduction and development. An instance changing just the other names satisfies Mask by congruence using the exceptional clause at the changed names. The theorem allows arbitrary such comparisons, and requires an n-round omission on each right side. Its conclusion is the simultaneous bound on the left. The printout listed propext and Quot.sound. This code does not check the extension to saved returns, the choice of losses or the PTS transport proof.

<details>
<summary>Check using the repository's complete development</summary>

```lean
import FrontierResearch.Delay
namespace FrontierResearch.Omission
open Tm Delay
variable {S : Type} {I J : S → Prop} {t u : Tm S}

inductive Head (I : S → Prop) : Tm S → Prop
  | atom {s} : I s → Head I (.sort s)
  | app {f a} : Head I f → Head I (.app f a)

inductive Mask (J : S → Prop) : Tm S → Tm S → Prop
  | atom {s} : Mask J (.sort s) (.sort s)
  | idx {n} : Mask J (.var n) (.var n)
  | app {f a g b} : Mask J f g → Mask J a b → Mask J (.app f a) (.app g b)
  | lam {f a g b} : Mask J f g → Mask J a b → Mask J (.lam f a) (.lam g b)
  | pi {f a g b} : Mask J f g → Mask J a b → Mask J (.pi f a) (.pi g b)
  | any {x y} : Head J x → Mask J x y

theorem Head.map (p : Head I t) (e : ∀ s, I s → J s) : Head J t := by
  induction p with
  | atom h => exact .atom (e _ h)
  | app _ i => exact .app i

theorem Head.ren (p : Head I t) (r : Nat → Nat) : Head I (t.ren r) := by
  induction p with
  | atom h => exact .atom h
  | app _ i => exact .app i

theorem Head.sub (p : Head I t) (r : Nat → Tm S) : Head I (t.sub r) := by
  induction p with
  | atom h => exact .atom h
  | app _ i => exact .app i

theorem Mask.ren (p : Mask J t u) (r : Nat → Nat) : Mask J (t.ren r) (u.ren r) := by
  induction p generalizing r with
  | atom => exact .atom
  | idx => exact .idx
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | any h => exact .any (h.ren _)

theorem Mask.sub (p : Mask J t u) {r s : Nat → Tm S} (e : ∀ n, Mask J (r n) (s n)) :
    Mask J (t.sub r) (u.sub s) := by
  have up : ∀ {a b : Nat → Tm S}, (∀ n, Mask J (a n) (b n)) →
      ∀ n, Mask J (lift a n) (lift b n) := by
    intro a b h n
    cases n with
    | zero => exact .idx
    | succ n => exact (h n).ren _
  induction p generalizing r s with
  | atom => exact .atom
  | idx => exact e _
  | app _ _ i j => exact .app (i e) (j e)
  | lam _ _ i j => exact .lam (i e) (j (up e))
  | pi _ _ i j => exact .pi (i e) (j (up e))
  | any h => exact .any (h.sub _)

theorem Head.step (p : Head I t) : Head I (dev t) := by
  induction p with
  | atom h => exact .atom h
  | app h i => cases h <;> exact .app i

theorem Mask.step (p : Mask J t u) : Mask J (dev t) (dev u) := by
  induction p with
  | atom => exact .atom
  | idx => exact .idx
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | any h => exact .any h.step
  | @app f a g b h _ i j =>
    cases h with
    | any k => exact .any (Head.step (Head.app k))
    | lam =>
      change Mask _ (.lam _ _) (.lam _ _) at i
      cases i with
      | any k => cases k
      | lam _ d =>
        apply d.sub (r := single (dev a)) (s := single (dev b))
        intro n
        cases n with
        | zero => exact j
        | succ => exact .idx
    | _ => exact .app i j

theorem Mask.rounds (p : Mask J t u) (n : Nat) : Mask J (advance n t) (advance n u) := by
  induction n generalizing t u with
  | zero => exact p
  | succ n i => exact i p.step

def Clear (I : S → Prop) : Tm S → Prop
  | .sort s => ¬ I s
  | .var _ => True
  | .app t u | .lam t u | .pi t u => Clear I t ∧ Clear I u

def Except (I : S → Prop) (x : S) := fun s => I s ∧ s ≠ x
def Tests (I : S → Prop) (t : Tm S) :=
  ∀ x, I x → ∃ u, Mask (Except I x) t u ∧ Clear (· = x) u

theorem Head.forces (p : Head I t) :
    ∃ x, I x ∧ ∀ u, Mask (Except I x) t u → ¬ Clear (· = x) u := by
  induction p with
  | @atom s h =>
    refine ⟨s, h, ?_⟩
    intro u m c
    cases m with
    | atom => exact c rfl
    | any k =>
      cases k with
      | atom a => exact a.2 rfl
  | app _ i =>
    obtain ⟨x,h,e⟩ := i
    refine ⟨x,h,?_⟩
    intro u m c
    cases m with
    | app f _ => exact e _ f c.1
    | any k =>
      cases k with
      | app k => exact e (.var 0) (.any k) trivial

theorem Tests.forbid (p : Tests I t) : ¬ Head I t := by
  intro k
  obtain ⟨x,h,e⟩ := k.forces
  obtain ⟨u,m,c⟩ := p x h
  exact e u m c

theorem Tests.clear (p : Tests I t) : Clear I t := by
  induction t with
  | var => trivial
  | sort => exact fun h => p.forbid (.atom h)
  | app t u i j | lam t u i j | pi t u i j =>
    apply And.intro
    · apply i
      intro x h
      obtain ⟨w,m,c⟩ := p x h
      cases m with
      | any k => exact False.elim (p.forbid (k.map fun _ a => a.1))
      | _ => exact ⟨_,by assumption,c.1⟩
    · apply j
      intro x h
      obtain ⟨w,m,c⟩ := p x h
      cases m with
      | any k => exact False.elim (p.forbid (k.map fun _ a => a.1))
      | _ => exact ⟨_,by assumption,c.2⟩

theorem joint (n : Nat)
    (p : ∀ x, I x → ∃ u, Mask (Except I x) t u ∧ Clear (· = x) (advance n u)) :
    Clear I (advance n t) := by
  apply Tests.clear
  intro x h
  obtain ⟨u,m,c⟩ := p x h
  exact ⟨_,m.rounds n,c⟩

theorem Clear.ren (p : Clear I t) (r : Nat → Nat) : Clear I (t.ren r) := by
  induction t generalizing r with
  | var => trivial
  | sort => exact p
  | app _ _ i j | lam _ _ i j | pi _ _ i j => exact ⟨i p.1 _,j p.2 _⟩

theorem Clear.sub (p : Clear I t) {r : Nat → Tm S} (e : ∀ n, Clear I (r n)) :
    Clear I (t.sub r) := by
  have up : ∀ {a : Nat → Tm S}, (∀ n, Clear I (a n)) →
      ∀ n, Clear I (lift a n) := by
    intro a h n
    cases n with
    | zero => trivial
    | succ n => exact (h n).ren _
  induction t generalizing r with
  | var => exact e _
  | sort => exact p
  | app _ _ i j => exact ⟨i p.1 e,j p.2 e⟩
  | lam _ _ i j | pi _ _ i j => exact ⟨i p.1 e,j p.2 (up e)⟩

theorem Clear.red (p : Clear I t) (d : Red t u) : Clear I u := by
  induction d with
  | refl => exact p
  | trans _ _ i j => exact j (i p)
  | app _ _ i j | lam _ _ i j | pi _ _ i j => exact ⟨i p.1,j p.2⟩
  | @beta _ _ a =>
    apply Clear.sub p.1.2 (r := single _)
    intro n
    cases n with
    | zero => exact p.2
    | succ => trivial

theorem omission (n : Nat)
    (p : ∀ x, I x → ∃ u v, Mask (Except I x) t u ∧
      Parallel.Rounds n u v ∧ Clear (· = x) v) : Clear I (advance n t) := by
  apply joint
  intro x h
  obtain ⟨u,v,m,r,c⟩ := p x h
  exact ⟨_,m,c.red (Delay.bound r)⟩
#print axioms omission
end FrontierResearch.Omission
```

</details>
