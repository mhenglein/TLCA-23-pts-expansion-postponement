# Which returns could defeat the closed identity?

15 December 2026 · Codex identity R2 · [#137 claim](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7721732482) · [#139 controls](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139) · base `db49c797f14fe2dbbcd26aad2771f14a32b463f7`

**Draft ordinary proofs and finite checks. Existence UNKNOWN.** I get the
equivalence in [the self-loop draft, tests 3 and 4](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3b4c94e5e1af2a0fe902f4e08a1de3230091144b/notes/2026-12-15-identity-self-loop.md#third-test-requiring-just-the-empty-context).
I do not get a failing loop. Here is a finite sufficient test against one.
It works on nonnormalizing programs, including a closed example in the
fourth test. It also proves preservation of the *chosen* sort throughout
the delayed example of #139. No new Lean verification or independent
review of this note is claimed.

**Main result.** In any PTS and R-valid context, decorate one ordinary
typing as in [C017](../research/claims/C017.md). If the finite graph below
has no cycle through a charged edge, **every reduct of this subject itself**
has an R assignment below the original type. In particular a literal sort
is preserved. Ordinary computation can cycle without charge. A failed
identity test would force a charged cycle for **every** decoration of
**every** reduct at e. It would also force a single actual infinite sequence
of failed sort premises, a stronger requirement than a cycle in the finite
graph. The [sixth test](#6-where-the-substitution-proof-stops) explains why
one more tempting exemption would already give universal historical EP.

## 1. Question, assumptions and independent check

Use [D, R and the two targets](../research/problem.md). Write ↠ for
compatible beta reduction, ≡ for convertibility and arrows in types for
unused binders. A handling proof for m at A responds to **each** m ↠ n
with n ↠ z and A ↠ B such that z:B in R, in the same context. It transports
along conversion of either input by confluence and reduction of assignments.
For the loop take e:e and (s,e,e),(e,s,e) for all s, with

    H = ΠX:e. X → X       i = λX:e.λx:X.x       G = H → e .

Both typed operands g:G and i:H already give g i:e in R. A lost reduct n
below that call has n:e in D by soundness and ordinary subject reduction.
At n:e the first ending needs n:e in R. The historical final expansion
also needs n:B in R with e ↠ B, hence B=e, besides the R sorting of e.
Thus even the weaker loss of this one sort at n would suffice. A failed
search at g i, or a failed choice of rule for n, cannot show this.
[Adams's printed display](https://tlca.di.unito.it/opltlca/opltlcasu30.html)
goes the other way and has the separate [C001 answer](../research/claims/C001.md).

My first test was to attack the upper proof at a dependent cast. The
following reconstruction uses [C033](../research/claims/C033.md),
[C088](../research/claims/C088.md) and [C109](../research/claims/C109.md).
All claims concerning the draft are conditional on those earlier results
with their stated hypotheses.

* Use legal triples and the test F of C033, L = F(U), U = F(L), L ⊆ U.
  A lower head applied to upper arguments remains lower at an ordinarily
  sorted result. Rename, concatenate the upper lists and apply its test.
  An upper head on lower arguments remains upper by the reverse choice.
  Use handling alone for an unsorted final sort. A variable is lower in
  an R-valid context, by neutral application and joining the domains.
* Put v=(∅,i,H). For upper w=(∅,g,G) take M=L ∪ {w}. In the test of i
  against M, the first argument T must handle e. The one-argument result
  λz:T.z handles T→T by repairing the domain at e. The second argument b
  is returned unchanged. A lower b accepts the rest. If b is w, the
  context must literally be empty. There can be at most one more argument,
  of type convertible to H, excluding w as H and G are distinct normal
  products. Upper g accepts it. This proves v in F(M), hence in U.
  The lower type argument G:e and the list G,g,i now witness failure
  upon adding v exactly when g i fails to handle e in this test.
  Conversely any loop excludes EP by C033. Substituting i exactly gives
  no further preservation theorem.
* Call a proof N if it uses only common rules and all its syntax, including
  intermediate assignments, is normal. Under ordinary substitutions by
  lower images into R-valid contexts, an N subject handles its assignment
  after all permitted maps and is upper when the assignment is sorted.
  A neutral spine is lower when sorted. Indeed at application the function
  is neutral in the original N proof, hence lower after substitution,
  and takes the upper argument. For a product repair the domain first,
  introducing a fresh lower variable converted in D to the old instance,
  then repair the codomain there. For a lambda with no arguments do this
  for its domain, repair its body, then request the resulting assignment
  reduction from the codomain premise and reduce the body assignment
  again before introduction. With a lower first argument use it directly
  as the new image and continue the lower list on the body. Formation
  premises come from inversion of the N product proof. The two base
  cases use variable images and axioms. Weakening restricts the map.
* For Z ⊢ E:e in N and the fourth-test projections q, write

      Cⱼ = Π Z₍<ⱼ₎.Xⱼ          qⱼ = λz:Cⱼ.z q₁ … qⱼ₋₁
      K = ΠZ.e      B = λZ.E     D₀ = K → e     r = λz:K.z q
      g = λp:H.p D₀ r B         g i ↠ r B ↠ B q ↠ E(q).

  The finite data require N sortings Xⱼ:e in their prefixes and R
  assignments to the qⱼ convertible to their specialized declarations,
  themselves convertible to Cⱼ → Xⱼ(q₍<ⱼ₎). The earlier q suffice
  to prove each qⱼ upper. Its empty test uses its normal R proof and an
  assignment join. A lower input at Cⱼ applied to the earlier upper q
  is lower at Xⱼ(q₍<ⱼ₎), hence accepts the entire remaining lower list.
  Ordinary conversion to the requested sorted type is essential here.
  B is upper by the N argument, r by the same lower-head calculation.
  For the R proof of r join each next domain separately and keep the
  instantiated codomain. Thus g has a normal R introduction and its
  one-input test uses the three upper arguments. The empty Z case works
  with K=e. This proves the finite positive certificate.
* Conversely take the C109 loss n:e in an R-valid Γ with no R-typable
  future. Close as ΠΓ.n:e in D. Represent that sorting by the enriched
  ordinary induction of C088, retaining N formation proofs. Each cast
  from m′:X′ to Y′ in Z,Δ′ uses X=ΠΔ′.Π_:e.X′, Y=ΠΔ′.Π_:e.Y′,
  C=ΠZ.X and a new c:C→Y inserted **before** Δ′. Here X′(q) ≡ Y′(q).
  Test the **old** list on X:e. If X(q) has no R-typed reduct we have
  the stronger loss already. Otherwise the reply V is a product.
  R inversion sorts V at some t and (e,t,e) suffices to introduce
  λz:C.z q at C→V. The generic neutral
  c (λZ.λΔ′.λ_:e.m′) Δ′ e has type Y′ and specializes back to m′(q).
  At application cast both operands, making the argument neutral, so
  substitution into the normal codomain proof creates no redex.
  At introduction cast the body to the represented codomain. Lookup and
  formation keep their declarations and input sorts, using the same cast
  for a required literal output. A bare sort without an axiom cannot
  convert to a sorted expression by confluence and ordinary reduction.
  This checks the exceptional case of C088. If all casts succeed,
  E(q) ↠ ΠΓ.n. Any R typing of any reduct of the latter would, by product
  inversion and substitution of the old variables at their reduced
  declarations, give an R-typed reduct of n. This also covers empty Γ.

Thus a failure gives a **single finite positive certificate** with an
unbounded negative condition, even if an earlier cast interrupts the
construction. In Ω⁺ this tests universal EP by [C092](../research/claims/C092.md).
In ★ it tests only ★. No transfer from the printed refutation is used.

## 2. Charge only a return to a stored type

The attempt to remove the final qⱼ by exact substitution has a precise
limit. Even given handling of Πc:(Cⱼ→Y).E in the earlier instance,
one can join the domain with the actual assignment, request the joined
domain and then substitute exactly at a further domain. This gives
**one** R-typed reduct of the instance. Reductions contracting a new
application of the inserted lambda need not factor through this request.
In particular qⱼ z can become z q₍<ⱼ₎ and start a new call. I instead
track where the new calls could send an abstraction's formation premise.

Decorate a finite ordinary derivation as in C017. Write each lambda as
λx:A.(b | B), storing a separately decorated proof of B:q from its
chosen introduction. The decoration also retains the formation rule.
Application and product have their usual children. Conversions keep the
subject decoration. Use fresh occurrence numbers even for equal terms
and copies of an identical subproof. Number variable occurrences with
their lexical binder known. The finite analysis uses these numbers.

1. For each position n compute possible lambda roots L(n). Seed a lambda
   with itself. At application n=(f a), for each l in L(f), include
   L(body(l)) in L(n) and L(a) in L(v) for **each** occurrence v bound by l,
   including occurrences in stores. Iterate to closure by union. Product
   binders receive no arguments. Free variables are fixed.
2. Use directed edges from a constructor to its written children,
   including domains but excluding stores. Also use n → body(l) and
   v → a for all the inclusions above. All these edges cost zero.
3. From a lambda to its store add an edge of cost one. Omit this edge
   only with a separate proof as below. Test for a directed cycle of
   positive cost. Equivalently assign each position a natural rank
   at least its successors' ranks plus the respective costs. If there
   is no positive cycle take maximal walk cost, which is finite after
   collapsing strongly connected components.

**Proof of the main result.** Carry decorations through any finite
sequence of subject reductions. C017's decorated substitution and
subject reduction keep the original D assignment. Concretely, reduce
inside a domain by changing the ordinary context of the body and store.
At a contracting root convert the decorated argument to the actual
annotation in D by joining products and projecting their domains.
Substitute in the body and every surviving inner store. Drop the
contracted lambda's store. At an application, ordinary correctness
sorts the instantiated codomain so the old assignment can be restored.
No R preservation under these steps is assumed.

Label surviving nodes by origin. An occurrence used at slot n can have
a root reached by zero edges from n. If that root is a lambda l then
l belongs to L(n) by the inclusions. More precisely, start each slot
with its own root. At a contraction the function root l was available
at the function slot, giving the edge into its body and the edges from
its variables to this argument. Append the already traversed paths
inside the body or argument. Copies retain their labels. Binding is
capture-free, so every substituted occurrence refers to a copy of its
original binder, even under later binders. A lambda's surviving store
starts at its own store slot, with the same substitution convention.
This induction uses the **inclusion edges**, not the claim that an
ordinary child can become its parent's head. Ordinary child edges
merely bound ranks. Thus real children never increase rank, and a
non-exempt stored type starts strictly lower. The same holds after any
further reductions of that stored expression as a subject.

In the R-valid context of any such decorated judgment m:T, prove
m:U in R for some T ↠ U by induction on (rank, written subject size),
ignoring stored fields for size. Strip trailing conversions by joining
the inferred assignment with the target. Equivalently use ordinary
generation through conversion and weakening at each constructor.

* Axioms and lookups give the starting assignments. For a product,
  induction gives the exact sort of its domain, then the exact sort
  of its codomain in the resulting R-valid extension. Use the given rule.
* At application, obtain an assigned product below the ordinary one and
  an argument assignment below its domain. Join these domains and reduce
  the assignments, leaving the codomain alone. Its instance reduces
  from the ordinary return.
* At λx:A.(b | B) of rule (p,q,u), get A:p and b:V with B ↠ V.
  Lift **this very reduction** on B by decorated subject reduction
  in the R-valid extension. The rank at V is strictly lower, whatever
  its size, so V:q in R. This forms the required product and lambda.

For a nonliteral target a separate passing decoration of its ordinary
sorting, when supplied, gives the R premise of a historical final step.
The graph theorem alone states assigned-type recovery. For g i:e or
any reduct at e it gives the exact R judgment without that extra test.

**Actual necessity.** From any failed weak conclusion descend through real
premises as long as one fails. Context extension uses a domain proof
already recovered. At a first stuck lambda all the real premises succeed.
For *every* possible R assignment V to the body below B, no V ↠ V′
can have an R sort t compatible with any available domain sort p′
through any (p′,t,u′). Otherwise introduce at Πx:A.V′ and join the
assignment. Choose one V. Its ordinary q sorting follows from B:q.
This is a new failed judgment at a lower slot if ranks exist. Without
ranks repeat, following the **actual** reductions with labels, under
strictly more binders. Finite syntax forces a recurrent charged edge.
The converse is false. For example a call-to-body edge can link two
different copies with independently acquired arguments. A cycle alone
does not track those arguments along a common reduction.

## 3. Two exemptions and the substitution argument

**Identity.** For a literal body x of its own lambda, omit the charge
when every possible domain sort p for this introduction admits some
(p,p,u). Repair the annotation at its original sort p. Use lookup and
the product with that same annotation on both sides. Its codomain
converts to the stored one by ordinary variable generation. Join the
assignments. A reduction in the annotation cannot change the body.
Do not assume the diagonal rule in a general table.

**Lookup.** Assume the mixed rules at e. Consider a lambda

    λd:e. j a₁ … aₙ,       j : Πw₁:A₁.…Πwₙ:Aₙ.B

where j is bound by a surrounding **product**, and the displayed
declaration prefix is literal. The a's can mention d. There is no
normality requirement on the A's. The following finite test permits
omitting this lambda's charge.

Mark the w's inside B. In a product mark its new variable exactly
when the domain has a free marked variable. At each expression do one
of the following, in order.

* If it contains no free mark, accept it whole, including any lambdas.
* For a product check both fields with the indicated extension.
* For a spine headed by a variable bound by a product, check all its
  arguments. Include a bare such variable.
* Optionally, **if every aᵢ is itself a variable bound by a product**,
  accept λs:e.v with v such a variable or s. Reject otherwise.

The product binders used for this test include those in the displayed
prefix and in the lexical surroundings. A product is never a beta
redex. A surviving occurrence referring to its variable retains that
declaration up to reductions, weakening and substitutions for older
lambda variables. If we descend into a store under that product, the
declaration is in the context there too. The test persists. Older
images cannot contain the fresh w's or their descendants. A reduction
in an unmarked piece cannot introduce a free mark. Marked product and
spine constructors persist, since their heads cannot be replaced.
A domain may lose marks, in which case the test only gets easier.
These observations apply also under binders in retained copies.

Here is the required **substitution lemma**, with the two levels of
precision separated. In an R proof call some variables stable, with
declarations depending only on earlier stable variables. Map to an
R-valid context. Give stable variables exact R images at their
instantiated declarations, the others R images at convertible
assignments. Extend under a binder by a fresh variable, stable if
its domain mentions only stable variables.

1. For a subject using only stable variables, its assigned type uses
   only stable variables and exact R substitution works. First prove
   the free-variable assertion without substituting. Use induction
   on R, at introduction first on the body to see that the product
   premise is stable. Reduction of assignments cannot add variables.
   At application project the assigned product and substitute the
   argument. Now induct again for exact typing. At a lambda the
   product induction gives validity of the new extension, then use
   the body induction. At weakening restrict the map. All other steps
   are the usual exact substitution operations.
2. For a subject passing the recursive test with unstable variables
   marked, its instance has an R assignment below the instantiated
   original one. For the optional last clause require variable images
   for all unstable variables. Stable subtrees use 1. For a variable
   join the two assignments. At product formation both sort inputs
   are recovered exactly, including under the fresh declaration.
   At applications use the same domain join as in §2. A final type
   reduction uses confluence. In the only extra lambda case the body
   becomes a variable with an R-sorted declaration by context validity.
   Its type converts to the specialized old body type by variable
   generation and the map hypotheses. Use e:e and (e,t,e) at the
   declaration's actual sort t, then join. This last argument works
   even if the mapped variable has a different declaration sort.

To apply this, invert the R formation of j's declaration in the
current valid context. Recover B:q under the formal telescope. Map
its older variables by weakening, and wᵢ to the current aᵢ. Ordinary
generation of the variable spine gives the required argument types
up to conversion, by product injectivity. The smaller real argument
proofs in §2 give the compatible R assignments. To be precise, peel
the decorated applications, using the ordinary assignment at each
argument occurrence. The assigned product at the head is convertible
to the declared product, so each domain matches the written instance.
Part 2 gives B[a]:q **exactly**. Apply j by joining each domain alone,
so the return is B[a]. Form e → B[a] and introduce. Ordinary variable
spines have a unique type up to conversion even in a multivalued table,
by lookup and product projection, so one last join suffices.

In particular this argument allows a live, nonnormalizing expression
inside an unmarked field of a dependent return. It extends the bare
syntax argument used in [C097](../research/claims/C097.md) in this
specific substitution setting. Merely checking whether the parameter
name occurs inside a lambda would miss dependencies through intervening
declarations.

## 4. Examples and attempts to falsify the test

The [small checker](../experiments/overnight-identity-r2/check.py)
constructs one D decoration per input. Its conversion routine checks
positive joins by weak-head reduction and structural recursion, raising
on its limit. At application the inferred function type reduces to the
selected product. Ordinary regularity and subject reduction justify
conversion to it. The two fixture tables have self-axioms for both
sorts used as targets when reducing an inferred assignment to a sort.
The script reconstructs the edge constraints from the final root sets
and verifies ranks on **all** nodes, or displays a cycle of the finite
approximation. A cycle has status UNKNOWN.

**An exact mismatch.** In the one-sort fragment let Z start with
u:H→H. Use X₁=H, q₁=λz:H.z. Put

    R₀ = u i e e        Y = R₀ → R₀      C₂ = Πu:(H→H).e→e
    v : C₂ → Y          q₂ = λz:C₂.z q₁
    E = Πf:(Y→e). f (v (λu:(H→H).λd:e.d)) .

Here X₂=e→e and the inner u is fresh. All generic proofs are N.
The second projection has R type C₂→(e→e), convertible to its
specialized declaration but unable to take that unreduced assignment
in R. Indeed z q₁ has only e→e by inversion. The fourth-test g i
still reduces to Πf:((e→e)→e).f (λd:e.d). The graph on the entire
call has rank 2 with no exemptions, giving e even at intermediate
reducts.

**Divergence.** Use the [C018 construction](../research/claims/C018.md#a-loop-with-a-visible-identity)
at sort 0 with F=λT:0.frame(T). It gives
Tᵢ ↠ frame(Tᵢ₊₁). Each frame below has a persistent product path to
its input. No T₀ has a normal form, since by confluence such a finite
normal form would have these paths at every depth. In the following
list bind each displayed parameter and take 0 as e in the one-sort
tests.

* Identity uses Πk:((T→T)→0). k (λd:T.d), exactly C018. The raw graph
  cycles. Omitting just the identity store gives rank 2.
* Lookup uses Πy:(0→T).Πk:((0→T)→0). k (λd:0.y 0).
* Dependent uses Πv:T.ΠR:(T→0).Πj:(Πw:T.B(w)).
  Πk:((0→B(v))→0). k (λd:0.j v) with B(w)=T→R w.
  The domain T may carry the entire loop and is independent of w.
* Hidden changes R's declaration to (0→T)→0 and B(w) to
  T→R (λs:0.w). The basic lookup test still cycles. The extra
  variable clause gives rank 2. The argument v remains a variable.
* Covered uses V=(λb:0.0→b) T and L=0→T. Set
  B(w)=k (λs:0.w 0) and take the frame

      Πv:V.Πk:(L→0).Πj:(Πw:L.B(w)).Πl:((0→B(v))→0).l (λd:0.j v).

  Even the extended graph returns UNKNOWN. **Exposed** changes V to L
  by one contraction under the original operator. Now the lambda in
  B(v) has a visible lookup and the graph has rank 2. By confluence
  this gives handling of the covered seed. It does not transport exact
  R derivations backwards. This falsifies using a cycle as negative
  evidence.

**Delayed agreement.** Use [the other investigator's example, table
1563](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/b9d581ccdcafa9c57c91bd2be904813b1ac547b0/notes/route-a-copies.md#try-to-falsify-the-test)
with axioms 0:0, 0:1, 1:1 and rules 000,101,110. Under V:1 let
frame(T)=V→((λz:1.z) 0→T). The inner argument uses 0:1.
Two uses of domain sort 1 return the body sort to 0. On ΠV:1.T₀
the unpruned graph gives rank 2 and exact R sort 1 at **every**
reduct. Inverting formation forces R sort 0 in V:1 on every reduct
of T₀, since only 101 gives output 1. In particular the Uₙ in that
note are safe at 0 however late the alternate proof at 1 agrees.
No comparison of incomparable stages or bound on n is needed.
For target (λz:0.z) 0 the R sorting at 0 and contraction to 0 give
the historical last step as well.

## 5. A finite nonnormalizing input to the exact test

Here is a compressed specification of a closed normal g, including
a recipe for **all** its positive certificates. It uses just e:e and
(e,e,e), so embeds in Ω⁺ at its fresh e. It is a control that passes i.

Take the identity version T₀ of §4. Use the inferred ordinary proof
tree from `check(tower("identity"), package=True)`, reading 0 as e.
At every application also include the inferred formation of the
product obtained by weak-head reduction of the function assignment.
Use §1's cast, even for redundant changes, in this fixed recursion.

1. Represent lookups by the matching local variable and sorts by e.
   At each product and lambda represent the domain and cast it to e
   in the generic context. Represent the second field under that domain.
   At a product cast the second field to e too. At a lambda introduce
   at the generic body's own assignment.
2. At an application first represent the selected product formation,
   then the function and argument. Cast both to the represented product
   and its domain respectively. Apply. At the outermost end cast the
   represented T₀ to e once. Treat each traversal as fresh and append
   the next projection only after its premises. Use the resulting Z,E,q
   in the formula for g in §1.
3. The generic assignment has an N sorting at each stage. This follows
   from the declaration at a variable, from e:e at sorts and products,
   from the body invariant at a lambda, and from neutral substitution in
   the represented codomain at an application. Every cast target has
   its indicated N sorting. The one-sort rule permits all these pairs.
   Ordinary source and target assignments are convertible by the
   positive checks at the corresponding rule. This includes domains
   and product bodies whose inferred sorts reduce to e.

Why are the R premises for these casts noncircular? For **each** original
assigned type T in original locals Δ, and each domain in its prefix, the
checker separately verifies a D sorting at e and a passing graph on its
open syntax. Free variables are fixed. Induct on prefix length to obtain
R validity, then §2 gives T:e in R. Thus the closed product
ΠΔ.Π_:e.T has an R sorting. It is a reduct of the cast source X(q),
since represented declarations specialize to the old ones by reduction.
Use this very product as V in §1. In particular the proof does not need
handling of the growing list to justify its next entry.

The finite recipe uses 6,661 distinct enriched inference calls and 5,618
distinct open sorting obligations, with 70 distinct decorated expressions
after forgetting contexts. Their maximum rank is 1 using only the identity
exemption. Counting casts with multiplicity gives **18,101 projections**.
The count adds one for a lambda, two for a product, two for an application
in addition to its three subtrees, and one at the end. The script checks
this description without materializing the expanded telescope. The proof
that the recipe works is mathematical, not a kernel check of that tree.

Now g i ↠ E(q) ↠ T₀. Section 4 gives e at every reduct of T₀.
Join any reduct of g i with T₀ and use the typing at that join. Thus
**g i handles e and has no normal form**. This gives a concrete reason
not to stop a search when an exact identity supply starts an infinite
computation. It does not establish exact R sorting at every intermediate
of this larger g i.

### A counterexample to completeness of the first two exemptions

Keep the same construction but use this **applied** frame in ★.

    V = 0 → T       B(w) = T → ρ (λs:0.w 0)
    frame(T) = Πv:V.Πρ:(V→0).Πj:(Πw:V.B(w)).
               Πk:((0→B(v))→0). k (λd:0.j v)

**No D decoration of any convertible representative of this seed
can pass §§2–3.** Yet every reduct of the seed has R sort 0.
This strengthens the negative check on a particular graph above.

For the impossibility, follow the [C018 argument](../research/claims/C018.md#why-no-choice-works)
in the decorated syntax. From a representative convertible to Tᵢ,
join with frame(Tᵢ₊₁). Its products persist, as do the variable spines
and the displayed lambda with body j v. Its label must be charged.
An exempt identity would still have its bound variable as body. A
lookup exemption from §3 would still satisfy the test, but the
declaration of j contains the marked use w 0 inside a lambda.
That use survives *every* reduction. The stored result converts to
B(v) by ordinary variable and application generation. Reduce the
store to a join with B(v). Enter the domain of this product. It
converts to Tᵢ₊₁ under the extra binders. Thus the charged jump
can be repeated without end. No choice of convertible stored types
or preliminary computation removes it.

Here one further exemption works. The checker calls it `bridge`.
Only the given positions of v,ρ,j,k under four products are used.
Allow independent reductions of their fields. It suffices that v's
declaration is Πx:0.U, ρ's declaration is A→0, and j's is

    Πw:D. C → ρ (λs:0.w 0)       with w absent from C.

All these conditions persist at a surviving λd:0.j v. Invert the
current R-valid declarations. The first gives a sorted U[0/x] by
exact substitution since 0:0. Thus λs:0.v 0 has an R assignment
0→U[0/x]. It converts to A by the ordinary sorting of j's return
specialized to v and uniqueness up to conversion for the variable
spine v 0. Join to apply ρ at sort 0. The field C is R-sorted by
inverting j's declaration and dropping w by strengthening. This gives
the R sorting of the whole specialized return, even if D and the
declaration of v have reduced differently. Apply j to v by a domain
join and introduce the required lambda. This justifies removing its
charge. With this additional rule the graph has rank 2.

For this frame the same finite recipe yields a second closed normal
g with **18,175 projections**. Its 6,740 enriched judgments give
5,671 sorting checks, 89 codes of maximum rank 1. Thus g i handles
e even though *no* convertible representative admits the earlier
two-exemption certificate. The proof of the extra exemption uses
only 0:0 and 000 at the visible calls and the actual formation
premises. The one-sort proofs lift to Ω⁺ by inclusion. The persistent
charged walk uses ordinary variable generation, so extra sort choices
do not remove it.

## 6. Where the substitution proof stops

Now remove the requirement that v's own product is visible. The
marked variable is still **applied once** inside the lambda.
Even the following single case, with j's declaration a literal
product, is equivalent to universal EP.
Here o is the **old** distinguished sort in [Ω](../research/claims/C024.md),
different from the new e of Ω⁺. Use the second restricted input of
[C068](../research/claims/C068.md#the-two-restricted-tests) in Ω,

    Γ ⊢R W:o       W = (λx:A.Πu:o.t) a  ↠  o → J
    Γ ⊢R I:o       I → J = t[a/x]       u unused.

Set L=o→I. Extend Γ in order by

    v:W,       k:L→o,       j:Πw:L.B(w),       B(w)=k (λs:o.w o).

**Claim.** For all these data, existence of any R typing of
λd:o.j v is equivalent as a test to universal EP. Equivalently test
the single substitution B(v):o in R. All these contexts are R-valid.

Indeed under w:L the call w o has assignment I and the abstraction
has type L by weakening I's sorting. This proves B(w):o, hence the
declaration of j using o:o and (o,o,o). The assignments W and L
join at o→J. Apply j to v by reducing the domain alone. This gives
j v:B(v) already in R. In D, convert v to L, repeat the proof of B(w)
to obtain B(v):o, and form the wrapper lambda at o→B(v).
Consequently EP gives the requested R typing, even if the derivation
ends by a final expansion.

Conversely every R assignment of j v reduces from B(v), by variable
and application inversion. B(v) is normal. Any introduction typing of
the wrapper therefore sorts B(v). Inverting its application supplies
an R typing of λs:o.v o. Drop d,j,k by [R strengthening](../formal/FrontierResearch/Thin.lean#L116-L131)
to recover the exact C068 test. The application with head k can only
have sort o, so this also proves the asserted equivalence with B(v):o.
Conversely its R sorting permits the wrapper directly. These arguments
work on the old data inside Ω⁺ by [reflection](../formal/FrontierResearch/Guard.lean).
For ★ the same construction tests only the one-sort question.

Thus the obstruction is already present for **one applied marked
variable** at an otherwise literal lookup. Omitting the charge in full
generality here would require the very implication that C068 isolates.
Any failure input also forces a positive-cost cycle for every ordinary
decoration of I:o and W:o separately. A passing graph on I gives J:o
by its one step. A passing graph on W sorts o→J at o, hence J at o
by inversion in Ω and substitution of o for the unused binder. Either
one forms λs:o.v o. More strongly, a passing decoration on any
convertible representative at o would give a sorted reduct of J by
joining, then inverting and removing the dummy binder on the W side.

## 7. A smaller place to check in the original R proof

An attempt to blame the recurrent lambda on the supplied argument
does not suffice. [C106](../research/claims/C106.md) even permits
a normal unary identity at a lambda-free type in a different fixed
test in Ω⁺. Its own identity store need never be charged. More
usefully, its simultaneous **open** failure permits the following
test without any flow from an inserted lambda.

**Local criterion.** Change a declaration in an R-valid context to
a convertible declaration, keeping the remaining syntax, with the
new context R-valid too. Mark the changed variable and each later
variable whose declaration mentions a mark, including under proof
binders. Take an R derivation m:T in the original context. At each
introduction λx:A.b with any free marked variable in b (including
x if marked), look at its introduction codomain B:q. Check a §2
decoration of **B:q alone** in its original open context with all
free variables fixed, including x. It is enough to have some such
decoration, with the §3 exemptions if applicable, for each of these
sites. Then m has an R assignment below T in the new context.

Induct on the R proof, or on its height using inversion of the
introduction's product proof. At a changed variable use a common
reduct of declarations. Weakening restricts the change. Application
joins domains and product formation recovers both sorts exactly.
For a lambda recover the domain sort first, extending at the same
written annotation. If the body contains no mark, its original
assignment B and the B sorting transport exactly by §3 part 1.
Otherwise the body gives V below B. Transfer the selected ordinary
decoration of B:q to the changed extension. At variables this uses
ordinary conversion at the original declaration, available by
ordinary context conversion. No subject or stored field changes.
Apply §2 just to B ↠ V and form the product. Final assignment
reductions compose using joins. The rank of the *whole program*
is immaterial. In particular an open store can pass even if filling
its variables would create cycles.

Apply C106 with its J,J′, h:J→J′ changing to h:J→J. If the fixed
polymorphic loop exists in Ω⁺, there is a b:e in R under the former
declaration with no R-sorted reduct under the latter. **Every original R proof** of b:e
then has a marked-body site whose open B:q fails the criterion for
every decoration. In fact descend to a first failed inference as in
§2, now comparing the two contexts. The old B:q has its original R
proof. In the changed extension the body has an R assignment V below
B, yet no reduct of V can have any sort compatible with the domain
through any rule. Consequently even a passing D decoration at q on a
convertible representative in the original context is impossible.
Transfer that decoration, join with V and apply §2 at q to contradict
the exclusion. This pins the recurrent obstruction to a particular
open sorting in a finite proof. It is not a proof that the offending
lambda is a subterm of the written b, since it may occur in a proof
of formation.

**Next falsifiable step.** At this first marked site test the case
where the body uses h only through an argument whose *return type*
does not mention the formal argument. Can an assignment change still
pass out of that application into the required codomain? Follow
function positions and type reductions also in the stored sorting
proofs. An earlier changed lookup on the function side would defeat
a test based only on the written argument. I stop this route at the
seven tests above.

## Evidence and limits

Run from the repository root with Python 3.12.5, one process, no external
packages, random inputs or proof search.

```sh
python3.12 -B experiments/overnight-identity-r2/check.py
python3.12 -B scripts/check.py
git diff --check
```

These are scoped controls and infrastructure checks. They do not run
the repository reproduction suite or formal build. No registration,
shared ledger or main update is included in this draft. The self-loop
and delay notes linked above are other workers' branch evidence.
The underlying loop construction is credited in
[C018](../research/claims/C018.md). The [earlier family proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3b4c94e5e1af2a0fe902f4e08a1de3230091144b/notes/2026-12-14-product-depth.md#the-same-seed-really-does-pass-h)
already gives handling for that seed. Here the rank test proves
the chosen sort on each reduct, and separately gives the finite
representation used for the closed identity. Historical EP stays open.
