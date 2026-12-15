# Domains for individual uses

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7733137821) · [Problem](../research/problem.md)

**Result.** [All the closed projections](#fifth-test-supply-every-projection-with-its-applications-active) of a modified normal representation can be supplied with live bodies. [One active use](#seventh-test-activate-just-the-two-outer-applications-of-the-return) can run through its argument, including a local suffix at the exact transported declarations. [One marking need not serve both purposes](#eighth-test-can-one-marking-do-both-jobs), even with arbitrarily many copies. This limits a proposed proof strategy. Historical EP remains open.

## Route before investigation

In [the test with separate copies](2026-12-15-independent-copies-of-a-declaration.md#eighth-test-the-index-in-a-dependent-return), a finite computation can be supported or a proof can be supplied. We need these together. Try giving each use at a binder its own domain, and keep only one sort proof for the annotation that survives. The intended proof of historical EP is to lift every required computation on an expression from [a normal derivation](2026-12-15-identity-self-loop.md#exact-normal-derivations) with the closed projections of [C088](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax). Try first to break substitution, then product conversion, then the induction with a demand at an actual projection. Test the shared indices of the polymorphic identity, typed self-application and the persistence test with two children. Seek an unconditional statement including actual supplies, or identify the exact point where that argument fails. Stop within eight unsuccessful tests.

## First test. One sorting for several domains

Use [synchronous steps and the two judgments](2026-12-15-independent-copies-of-a-declaration.md#sixth-test-support-any-finite-β-computation). Make the following changes.

* At **both** kinds of binder put a vector of domains A₀,…,Aₙ₋₁. Require coherence, meaning that the ordinary erasures are identical before external substitution. Only A₀ needs a weak sorting. Declare the group by xⱼ:Aⱼ. The domain in the erased binder is |A₀|. The whole vector is outside the scope of these names.
* In both applications substitute the given vector into the return. In a live application require the jth argument strongly at Aⱼ. In a frozen application keep the ordinary comparison with |A₀|τ. Terms in the same vector still have to erase identically before τ. As in the previous note, τ is fixed on external names, whose actual R assignments justify lookup.
* Treat a step in a domain like a step in an argument. Step at one erased address in all its representatives. This includes the extra domain entries at **every** enclosing binder through whose domain the address passes.
* A decoration retains just the proof at A₀. Discard the other domains, recursively, when checking termination. Keep every argument in a vector of inputs to an application. Keep the saved return at each lambda.
* At a frozen application or frozen lambda allow changing the assignment **strongly** by the full comparison of [test seven](2026-12-15-independent-copies-of-a-declaration.md#comparing-possible-replies). Thus T precedes V if after every coherent local substitution every synchronized reduct of T has supplied erasure reducing to that of some synchronized reduct of V. Retain this rule weakly for any subject and keep labelled conversion at both strengths.

As before, declarations in auxiliary derivations only have to be well scoped, and local groups must have coherent domains. The target of the R inference must always be R-valid, using just the one ordinary declaration for each group.

**Theorem.** For either judgment M:T, if the indicated decoration is strongly normalizing under compatible live contractions at unrestricted locations, then |M|τ has an R assignment |V|τ for some T ⇒* V.

**Verification.** Synchronous steps remain confluent by the same union of parallel schedules as before. At a domain use the very same residual addresses in all N entries just as at an argument, including at a product. At a contracted root the entire domain vector is discarded. In particular conversion of two products gives conversion at every corresponding domain, even though the steps witnessing the conversions of different domains need not be independent. Substitution uses simultaneous coherent images, with strong proofs at the respective declarations. Synchronized steps survive substitution. Stepping a vector synchronously induces a path on the substituted result by stepping at every erased occurrence of that group. In both assertions the new domain entries behave exactly like argument entries. Substitution commutes with deleting the extra domains in decorations, since an actual argument replaces a name and never takes any **domain entry** out of a binder.

The labelled substitution and subject reduction proofs now work with all N declarations. A domain change at a binder gives new declarations convertible separately at every index. Use the same group at the old declarations by strong conversion, so the body and any saved codomain proofs survive with unchanged decorations. The first domain sorting survives by subject reduction at that entry. At a live root contraction, strong inversion gives the introduction product up to labelled conversion. None of the stronger changes for frozen roots applies at a live lambda. Convert each argument to its required labelled domain. Substitute them into the strong body proof. This yields the specified contractum. At any trailing comparison on a frozen root the root is still frozen after a step or substitution, so the same change can be made again. The comparison persists under substitution by composition. All synchronized steps are still simulated in the decoration. In particular at a domain one sees exactly the steps at its zeroth entry wherever that binder occurs in the decoration.

For inference, the R sort of |A₀|τ justifies the one extension in which **all** xⱼ are lookup variables at |Aⱼ|τ, by equality of these supplied erasures. At a live application the zeroth argument again suffices for the R conclusion. The remaining arguments are needed for labelled substitution. The assignment comparison uses the identity substitution exactly as in the weak rule. At a lambda the return supplied by the body induction can still be reached in the saved codomain by labelled subject reduction, and its decoration is accessible. This proves the theorem by the previous induction on maximum reduction length and size, stripping final changes at a fixed decoration.

Requiring only *conversion* of the extra entries with A₀ would lose the lookup argument. For example take e:e with (e,e,e), A₀=e and A₁=(λx:e.e) e with both bits frozen. In the one-variable context the variable has no R assignment at this frozen expression or at any labelled reduct thereof. This is already a failure of the theorem for a lookup.

## Second test. The polymorphic identity with the two indices

Return to the example with two copies in e:e with (e,e,e). Write vectors also on the left of a binder. Put

    H = ΠX:[e,e].Πu:[X₀,X₁].X₁
    j = λX:[e,e].λu:[X₀,X₁].u₁      both live .

Let H° and i° be the canonical product and identity with X₀ in both entries of the inner domain and only index zero in the bodies. Use all live applications in

    (λy:[H°,H]. y₁ ⟨e,e⟩ ⟨e,e⟩) ⟨i°,j⟩ .

The erasure and all three erased steps from the previous example are unchanged. The product selected by y₁ still uses **different indices** for the visible inner domain and return. This time the derivation succeeds. In j, lookup of u₁ gives exactly X₁. Save X₁ and Πu:[X₀,X₁].X₁ at the two introductions. Lookup of X₁ gives the sort in the saved field. Use the canonical proof for i°. In the outer body both applications now have the required input typings and yield sort e as before. Save e. The simple types from the earlier example suffice, since the new names in the visible computation and saved fields have simple type o.

This example repairs the choice using a **second** occurrence of X₁ in a domain hidden at erasure. It does not show that both copies of an arbitrary supplied value can meet their respective demands.

## Third test. Simultaneous typing and computation in an exact proof

Take P₀, the [common rules](2026-12-15-reducing-exact-proofs.md#question-and-plan), without changes of assignment. Use any table. A trace here is a finite sequence of β steps each at an address using only function positions of applications and bodies of binders. Thus it includes any finite weak-head run. No condition is imposed on how an operand will be used **after** it is supplied.

**Theorem.** Given a P₀ judgment m:T and such a trace from m, there is a simply typed decoration of a strong elaboration M:T° realizing the trace. Take the canonical telescope. In particular this works for a well-typed polymorphic self-application. All visible terms reached have R typing at the original assignment.

Here canonical syntax uses only index zero, freezes every bit and repeats each domain and input. In the last assertion the R inference in fact gives the original assignment, since T° has no step. The last assertion also follows by a direct argument below.

### Proof

Construct the raw lift as in the [backwards path proof](2026-12-15-independent-copies-of-a-declaration.md#a-finite-path-lifting-theorem-for-raw-syntax), maintaining the additional requirements

1. every domain vector repeats the canonical annotation,
2. every zeroth input is canonical.

At all indices the old simple rules apply. In particular index zero always has simple type o. In reconstructing a contraction, every hole **inside or equal to** one of these prescribed canonical parts contains the canonical weakening of the operand. Use the new x₀ there and the canonical operand at the new zeroth input. This is valid also for holes that are the whole zeroth input. For all remaining holes use fresh positive indices with their former simple types after padding. Every new occurrence inserted to pad a vector repeats a zeroth entry. Canonical annotations never use new positive indices. Since the reconstructed contraction is outside all prescribed canonical parts, this preserves both requirements. Padding is otherwise unchanged. This proves the raw assertion.

In the canonical telescope, **every** such elaboration of a P₀ subject admits a strong typing at the canonical assignment. This assertion does not require the trace. Induct on the proof with all choices of the elaboration allowed. At lookup all entries have the canonical declared type. At a product sort the canonical domain and use the induction on the body. At a lambda do the same for the domain and body, saving the canonical codomain from the formation proof, whose two components are obtained by ordinary P₀ inversion. That codomain has a canonical proof independently of the body's bits. At an application the function induction gives a canonical product and all the arguments have its canonical domain, even at a live call. Only the zeroth name occurs in that product's return, and only the canonical input is substituted there. Thus the assignment is exactly the canonical form of the required substitution. Weakening and axioms are immediate. All extra saved fields are canonical, with canonical proofs recursively, so they are simply typable in the simple context of their occurrence. This proves the theorem.

As a direct check one may omit the indices in this particular result. At a root redex in P₀, invert the introduction and substitute in P₀. On the function side of an application the resulting assignment is unchanged, and in a binder body the context and any formation premises for the lambda assignment are unchanged. The restriction on addresses is substantive for P₀. With e:e and (e,e,e), f:Πt:e.t, changing a = (λz:e.z) e to e in f a changes the only possible P₀ assignment from a to e. The same subject change in R can still have effects on the available assignments.

The point of the elaborate proof is the invariant at the zeroth slot. It does not require the termination of all ordinary traces to type the selected one. In particular it uses **no variation** in the domains. A failure of transfer must use something beyond this part of exact typing.

## Fourth test. When may an active function change type?

The restriction of the comparison at a strong conclusion can be weakened substantially. Here is a precise criterion using the **individual** entries of the product domains. It also explains why making only positive occurrences of a type active can fail.

In the labelled calculus of the first test use the weak comparison there, written T ≼ V. Write T ⊑ V for the greatest relation on assignments in all local group scopes (at the fixed τ) with the following requirements.

1. T ≼ V.
2. For any coherent simultaneous local substitution ρ, if Tρ and Vρ reduce synchronously, by possibly different paths, to products Πx:A.B and Πx:C.D respectively, then

       Cⱼ ⊑ Aⱼ   for every j,       B ⊑ D   with x fresh .

Here and below a product domain is a vector. Compare open bodies in the extended scope without a typing constraint. Equivalently take the union of all relations satisfying these implications with themselves on the right. This union has the properties since the same witnesses for membership still work. It is a fixed point, since applying the conditions to the union gives a relation which again satisfies the implications.

### Laws and inference

This relation is closed under substitution. To prove it add all substitutions of its pairs. Composition gives both requirements including further substitutions under the extended scope. Also ≈ is contained in it, by confluence after every substitution and componentwise inversion. For transitivity compose the relation with itself. The weak comparisons compose. At requirement 2 the intervening type after substitution has a product reduct. Indeed a product reduct on the **left** forces a product reduct of the middle by requirement 1 when erasures cannot expose supplied heads. An external name could prevent this implication.

There is a correction needed to the initial two conditions here. An ordinary reduction **from** the product erasure stays a product, but the matching erasure on the right can already be a product by external supply alone. In the presence of external names, require in addition the following for ⊑, keeping ≼ unchanged.

3. If Tρ has a labelled product reduct then Vρ has one.

Use this third condition throughout. It is stable by composition of substitutions and holds for ≈. It gives the intervening product needed above irrespective of supply. At that product use the two comparisons in order on the returns and in reverse on the domains. This proves the composition assertion, since the composite satisfies the three conditions. The extra condition is automatic in the absence of external names. The erased result can be a product only if its labelled outer symbol is a product.

Allow a strong conclusion to change its assignment along ⊑ on **any** subject. The theorem of test one persists. Substitution uses closure, and at a step of a typed subject ending with this rule retain the rule. The only extra inversion needed is at an actual live pair. The live lambda's introduction product is now related by ⊑ to the product used in elimination, by transitivity. Apply condition 2 at the identity, without stepping the products. Change the assignment of each strong argument in the direction Cⱼ ⊑ Aⱼ. Substitute them in the strong body proof. Change its result by the substituted B ⊑ D. The decorations have not changed, and at the R inference condition 1 is just the previous weak comparison.

### Frozen assignments

With no external supply, the following is an exact description for canonical types.

    T° ⊑ V°    iff    T ↠ V and, whenever T = Πx:A.B, writing
                       V = Πx:C.D, one has C° ⊑ A° and B° ⊑ D°.

Necessity follows at the identity using [the canonical comparison](2026-12-15-independent-copies-of-a-declaration.md#comparing-possible-replies). For sufficiency use that comparison. At a product, after any substitution, the separately stepped domain entries are convertible to their original substituted entries. Apply closure under substitution, conversion and transitivity to the component hypotheses. The same holds for the codomains under the fresh group. An application T stays a frozen application after any labelled substitution and has no product reduct, despite any ordinary β steps starting at T. The other nonproduct constructors can only give the identical pair at a variable or sort. For a lambda both roots remain frozen. Thus conditions 2 and 3 hold as required.

This gives the third test also for R proofs **in which each assignment reduction satisfies this criterion**. In the extra induction case change the strong assignment by the rule just proved. For the formation of a lambda recover the domain and codomain proofs by inverting the sorting of its product. Any final assignment reduction from the original literal sort in such a sorting is trivial. The entire restricted telescope is R-valid. A reduction from a syntactic application to a product, even by contracting a lambda binding into a product, passes this test. A reduction within an existing product's domain from A to a strict reduct C with no return path does not pass. This restriction is on the actual comparison used in a derivation.

For example let A = (λz:e.e) e and take u:e. In R,

    (λx:A.x) u : A .

Reduce just the domain of the assigned product to e before applying. No proof of this call at a canonical A° in the strengthened calculus can activate this step and have a terminating decoration. After the contraction it would give u the exact R assignment A, impossible by lookup. This is already the failure of a **universal canonical assignment** for head computations. There is no loss of the sort of A or of every possible assignment of u.

## Fifth test. Supply every projection with its applications active

This test gives a uniform positive result for the actuals, including the comparisons made when supplying them **inside** every subsequent projection. They can all be active with strongly normalizing decorations. It changes the normal representation of [the earlier projection argument](2026-12-15-normal-inputs-for-head-observations.md#first-test-an-exact-supply-inside-a-normal-projection). Just making that argument's projection live does not address the possibly incompatible domains of two products.

### A harmless freedom at closed normal annotations

In the first and fourth tests we may sort a closed β-normal annotation at a lambda using **another** coherent domain vector with the same erasure, and use the original labelled domains for the body, the return and the assigned product. Retain the zeroth *sorting proof* in the decoration. Closedness of the erased annotation implies closedness of every entry before external supply, by coherence. Both choices are fixed by every substitution. Neither admits any step, since a synchronized step would erase to a β step. Thus subject reduction and inversion use the original domains as before, no step has to be simulated between the two annotations, and the erased context extension is the same. Forgetting extra domains and using the other annotation when constructing the decoration still commutes with substitution. The inference proof is unchanged. Below we use only N = 1 and no external names.

### A normal representation with a different return

Take e:e with (s,e,e) and (e,s,e) for all s, in particular Ω⁺ or ★. Set

    H = ΠA:e.A → A         i = λA:e.λx:A.x
    D(p) = ΠA:e.A → p e A .

Begin the older telescope Z with p:H and d:D(p), both supplied by i. Indeed D(i) ↠ H. These are the only two initial parameters. All declarations of Z have sort e, with exact normal proofs as in [the N convention](2026-12-15-identity-self-loop.md#exact-normal-derivations). Write q for the current list of closed normal actuals, starting with i,i. As before, require each to have an R assignment convertible to its successive declaration after supply.

Use a copied telescope W and a map ρ as in the earlier projection argument. Keep p unchanged. For **every** other parameter z:D, including d, put in order

    L = D[ρ]       w:L in W       ρz = p L w .

Here D stands for the appropriate declaration in the older telescope. The prefix of W preceding w already includes p. The map has exact neutral normal images. Under the same actuals q each composite image (ρz)(q) has R assignment exactly L(q) and reduces to the corresponding actual. Indeed L(q):e follows by exact R substitution with the preceding composite images. These reduce to the preceding actuals, so L(q) reduces to D(q), convertible to the given assignment. In i L(q) q_z join the domains, keeping the return L(q). This includes d. This induction also proves that the same q are admissible at the declarations of W.

At a cast take X,Y normal of N sort e in Z with X(q) ≡ Y(q). In the application to [C088](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax) they are the products over the local suffix and the dummy, with the respective source and target in their bodies. This time take

    C = ΠW.p e (X[ρ])            r = λF:C.F q
    U = i e ((X[ρ])(q)) .

Add c:C → Y to Z, supplying it by r. C is closed normal of N sort e. We have U:e by R since (X[ρ])(q):e by exact substitution. The return of F q is exactly U by joining just the domains. Hence r:C → U by R and U ↠ X(q) ≡ Y(q). All new data satisfy the induction hypotheses.

To use the new c at the cast, take the former generic F of type ΠW.X[ρ], with body m of type X[ρ] in W. Use instead

    λW. w_d (X[ρ]) m .

Here w_d is the **bare** variable at D(p) in W. The displayed term has the required type C in N. Supplying q and doing the head steps gives i ((X[ρ])(q)) m(q), reducing to m(q). In the cast of C088 the m used here is the abstraction of the transported local suffix and dummy over the transported subject. Apply c to this new argument and then the local variables and dummy as before. The term remains normal since its head is c. The result after specialization still reduces to the desired subject. The ordinary construction of [normal representatives](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) therefore goes through with this choice at every cast. In particular every closed ordinary sorting at e has a normal representative E:e in N whose instance E(q) reduces to the original subject. No sort of an arbitrary specialized X(q) was assumed. The additional initial variable d has no impact on the length of the local suffix.

### The simultaneous marking

Call an expression fully live outside protected products if every frozen bit lies **inside some closed β-normal product** in it. For N = 1 such an expression supports every finite ordinary reduction from its erasure. Protecting arbitrary closed normal terms fails, since a frozen identity could be applied from outside. Such a product cannot take part in a crossing contraction. The property with these pieces persists along reduction by substitution and copying. It follows that all finite reductions lift, including reductions under binders and in applied arguments. This assertion does not imply termination of an active term.

Use the following markings simultaneously. The superscript + activates every bit. A declaration of Z is marked as follows, in order.

* p:H and d:D(p) use +.
* Each c:C → Y uses C† → Y⁺. The mark C† is defined just below using the already marked declarations of the earlier Z.

In W mark each L by substituting the preceding marked images into the corresponding marked declaration. Use the same p and use the expression p L w with both applications live for the marked image, using this marked L. Denote this marked telescope by W*. Define

    C† = ΠW*. (p e (X[ρ]))° .

Freeze the entire return after forming the ordinary syntactic substitution [ρ]. In particular this is **not** the substitution of the marked images into X⁺. Every C† is a closed normal product. Although it has the marked telescope W* inside it, this entire product is a permissible protected piece of any larger expression.

Mark each initial i fully live. Mark each r by

    r* = λF:C†. F q*

where the lambda and all the applications are live and q* is the list of previous marked actuals. In particular none of the operative calls inside the projections is frozen.

**Theorem.** Every marked actual is strongly typed at its marked declaration of Z specialized by the earlier marked actuals. At **each** construction of W* the same list has strong typings at the corresponding successive declarations of W*, again with the preceding marked actuals supplied. Every one of these proofs can have a strongly normalizing decoration.

### Proof

Both initial typings hold. The second uses D⁺(i⁺) ⇒* H under the product binders, so the same strong proof of the live i at H suffices. For the induction maintain a little more information at each projection. Its strong proof will also give it type

    ΠF:C†.U° .

For any **closed** labelled V with |V| ≡ U and fully live outside protected products, this last assignment can be changed strongly to ΠF:C†.V. Indeed confluence gives U ↠ R and |V| ↠ R. The latter path lifts from V. Thus U° ≼ V, since U° is closed and irreducible. Moreover U° is a **frozen application**. It cannot expose a labelled product under any substitution. Hence U° ⊑ V by the fourth test. At the surrounding products the weak comparison follows by keeping matched domain reductions and lifting the answer inside the codomain. All reached domains are convertible to the same C†. All reached codomains are related by the return comparison and conversion. Condition 3 is immediate. This proves the change of assignment. Merely knowing U ≡ V with U a product would not give this argument.

Suppose the preceding projections all have these proofs. In W* after supplying the preceding marked actuals, p,d have the same comparisons as initially. Any later declaration is C† → V for that earlier projection, since its C is closed. Here V is its original Y⁺ with the marked composite images inserted. It is closed, its erasure is convertible to that projection's U by the unmarked calculation and it is fully live outside protected products. The last fact follows by induction on the marked images, because all inserted frozen parts are enclosed in closed normal products C†. The stronger conclusion just proved gives precisely the required typings. The argument also applies in Z with plain marked actuals in place of the composites.

It remains to justify the stronger conclusion for the **new** r*. Sort its closed normal domain by the canonical proof of C, using the freedom described above. In the body, use F at C†. Supply all the earlier marked actuals strongly by the W* calculation. The live calls yield the assignment

    (p e (X[ρ]))° [q* / W] .

It erases to U and is closed and label-irreducible. Indeed every old application is frozen and each inserted actual is normal. Its root is a frozen application. Thus it compares by ⊑ to U° even though q* has live bits. The same argument holds after weakening under F. Change the strong assignment to U°. Use the weak canonical proof of U°:e obtained from the given R sorting, and introduce at ΠF:C†.U°. This proves the induction step.

Finally all the marked subjects are β-normal on erasure. The domain proofs are canonical and all the saved codomains have canonical frozen decorations. The earlier arguments use the same kind of proof. In these decorations there is no contraction in the visible syntax, nor in any saved field. The changes of assignment do not enter the decoration. Thus these are even irreducible decorations. No universal normalization assumption on the unmarked U or its reducts was used.

## Sixth test. Try to supply the argument of one of those projections

The preceding theorem lives on one side of an application. The other side cannot always be made fully live at its assigned domain C†. This fails even with just the first two parameters and the dummy of a cast. In ★ let e = ★ and take

    X = Y = Π_:e.e          m = λ_:e.e
    C = Πp:H.Πd:D(p).p e X
    B = λp:H.λd:D(p).d X m .

Thus C is exactly the fifth test's C, since X contains no older variables. The argument B has an N proof at C, and is in the required form. Both initial actuals i,i are strongly typed at the marked W* declarations. Nevertheless **no** strong elaboration of B at C† with a terminating decoration after applying to those two live identities can support the computation

    B i i ↠ i X m ↠ m .

Indeed take both applications live. The return after the two arguments is the frozen application corresponding to i e X, with just the inserted i marked live. There is no labelled step in this assignment. Strong subject reduction followed by inference would type m in R at i e X. Lambda inversion forbids this application at the root of the assigned type. In particular a fully live B with a terminating decoration for the call cannot work.

Here is an independent check of the ordinary terms at precisely these indices. It verifies B:C and C:e and the R typing of the call, together with the path, the impossible literal assignment after the path and the surviving R assignment. It does not formalize the auxiliary labelled system.

```lean
import FrontierResearch.RootSubst
import FrontierResearch.Delay
namespace FrontierResearch.Individual
open Tm Regular Delay
abbrev e := star
def H := pi e (pi (var 0) (var 1))
def i := lam e (lam (var 0) (var 0))
def X := pi e e
def m := lam e e
def use (f a : Tm Unit) := app (app f e) a
def dom (p : Tm Unit) := pi e (pi (var 0) (use ((p.ren Nat.succ).ren Nat.succ) (var 1)))
def J := dom (var 0)
def C := pi H (pi J (use (var 1) X))
def B := lam H (lam J (app (app (var 0) X) m))
def U := use i X

theorem s : R P [] e e := .ax trivial
theorem h : R P [] H e :=
  .prod (u := ()) s (.prod (u := ()) (.start s) (.wk (.start s) (.start s)) trivial) trivial
theorem idt : R P [] i H :=
  .abs (.abs (.start (.start s)) (.prod (u := ()) (.start s) (.wk (.start s) (.start s)) trivial)) h
theorem j : R P [H] J e := by
  have a := Has.wk s h
  have t := Has.start a
  have y := Has.wk t t
  have p : R P [var 0,e,H] (var 2) H := .wk (.wk (.start h) a) t
  have f : R P [var 0,e,H] (app (var 2) e) X := Has.app p (.wk (.wk a a) t)
  exact .prod (u := ()) a (.prod (u := ()) t (Has.app f y) trivial) trivial

theorem pair : R P [] B C ∧ R P [] C e := by
  have z := Has.wk (Has.wk s h) j
  have x : R P [J,H] X e := .prod (u := ()) z (.wk z z) trivial
  have w : R P [J,H] m X := .abs (.wk z z) x
  have p : R P [J,H] (var 1) H := .wk (.start h) j
  have f : R P [J,H] (app (var 1) e) X := Has.app p z
  have b : R P [H] (pi J (use (var 1) X)) e :=
    .prod (u := ()) j (Has.app f x) trivial
  have c : R P [] C e := .prod (u := ()) h b trivial
  have d : R P [J,H] (var 0) (dom (var 1)) := .start j
  have g : R P [J,H] (app (var 0) X) (pi X (use (var 2) X)) := Has.app d x
  exact ⟨.abs (.abs (Has.app g w) b) c,c⟩

theorem test : R P [] (app (app B i) i) U ∧
    Red (app (app B i) i) m ∧ Red U X ∧ R P [] m X ∧ ¬ R P [] m U := by
  have r : Red (dom i) H :=
    .pi .refl (.pi .refl (.trans (.app .beta .refl) .beta))
  have f : R P [] (app B i) (pi (dom i) U) := Has.app pair.1 idt
  have g : R P [] (app B i) (pi H U) := .reduce rfl f (.pi r .refl)
  refine ⟨Has.app g idt, ?_, .trans (.app .beta .refl) .beta,
    .abs (.wk s s) (.prod (u := ()) s (.wk s s) trivial), ?_⟩
  · exact .trans (.app .beta .refl)
      (.trans .beta (.trans (.app .beta .refl) .beta))
  · intro t
    obtain ⟨_,_,a,_,_⟩ := Repair.generation t
    obtain ⟨_,_,bad,_,_⟩ := a.pi_inv
    cases bad

#print axioms pair
#print axioms test
end FrontierResearch.Individual
```

From `formal`, Lean 4.33.1, `LEAN_NUM_THREADS=1 lake env lean --stdin` at base `234fbed9905c7130069b89ff1416ebcfe915a8a9`. The explicit output sort of the product rule was needed in the Lean proof. The final report used no axioms for `pair` and only `propext` and `Quot.sound` for `test`. The ordinary call and its contractum both admit R typings, so these checks give no counterexample to historical EP.

## Seventh test. Activate just the two outer applications of the return

For one chosen use we can repair the previous example uniformly. Both sides of the projection call can run, including **all** the final local arguments in an exact context. Keep the earlier marked actuals and W* of test five. Make the following change at the current projection only.

    C‡ = ΠW*. p e (X[ρ])°       both displayed applications live
    G  = (X[ρ])°[q* / W]
    V  = i⁺ e G                 both displayed applications live

The superscript ° applies to the whole ordinary X[ρ] before marked substitution. In particular G need not be the canonical expression for its erasure. In G the inserted actuals are normal and every application outside them is frozen. There is no labelled reduction in G, although its erasure can diverge.

**Claim.** Let m:X have an N proof in Z. Use the new r‡, with just the annotation C† of r* changed to C‡. It has a strong typing at ΠF:C‡.V. There is a strong argument

    B = λW*. w_d (X[ρ])° M

at C‡, with M the canonical m[ρ] or with any initial lambda prefix of this m made live. Both applications to w_d and all lambdas over W* are live. The resulting call r‡ B with live application admits a terminating decoration and the computation

    r‡ B ⇒* B q* ⇒* i⁺ G (M[q* / W]) ⇒* M[q* / W] .

At V it has a strong typing. At **any** closed ordinary Y′ convertible to X(q), including Y(q), it has a weak typing at (Y′)⁺. This last part does not require a labelled conversion between products. All typings of the call persist along the indicated path.

### Preparing the argument

First in W* give every canonical (ρz)° its canonical specialized declaration (D[ρ])° **strongly**. For p this is lookup. Assume the earlier claims. Substitute them in the canonical exact proof of D:e in Z, obtaining the canonical L°:e, where L = D[ρ]. The frozen applications of p to L° and w use only the erased domain comparison at w, which holds by identical erasure of its actual marked declaration with L°. They return exactly L°. Thus the next canonical image is available, including for d. All proofs used here have frozen decorations, even when the declaration used at a variable has live bits.

The same substitution in the canonical N typings of X and m gives (X[ρ])°:e and M:(X[ρ])° strongly in W*. Any selected initial lambda prefix of m can be made live by the proof of test three **before** this substitution. The codomains saved there stay canonical after the substitution since the images were canonical. The variable w_d has declaration D⁺(p), so its strong applications to these arguments give exactly p e (X[ρ])° with the two displayed applications live.

For abstraction over W*, its actual domains need sortings. They are marked L's which have **the same erasure** as the sorted canonical L° just constructed. The freedom at a closed normal annotation from test five does not cover a general open L. We need to check this point separately.

### Open normal annotations

We can choose the *written* annotations of B to be canonical and their assignments to use the marked domains in W*. More generally at a lambda let the annotations used for the written syntax and the domain sorting be a vector A, and use another vector A′ for the group declarations and the assigned product. Require A ≤ A′ entry by entry, allowing only activation of bits with no index changes, in the sense of [the original permission comparison](2026-12-15-independent-copies-of-a-declaration.md#permissions). Thus the erasures agree. This rule can be used in addition to the closed special case or by itself here.

Indeed the comparison persists under any labelled substitution. When a synchronized step occurs in A, a step in A′ at the same address gives a new comparison, by following all representatives and using monotonicity of simultaneous substitution at the selected pairs. Use the new declarations, converting each back to the original for the premise proofs, and restore the original assigned product by labelled conversion. The decoration records the domain sorting at A and takes exactly the actual steps. At a root contraction the **assigned** domains A′ were used in the body, so strong inversion still supplies the needed argument proofs. In the R inference the common erasure is what justifies the lookup. All other cases are unchanged. The same proof works for a product formation with assignments of the bound variables activated and the written domain sorted as before.

In B above, λW* therefore specifies the declarations for the body and the assignment. Write the canonical domains in the subject, using the sortings just proved. Each domain of W* differs from the canonical one only in bits. Sorting the return when rebuilding the lambda prefix uses (X[ρ])°:e and p:H with live applications. There is a detail about **the product in the saved field**. The product assigned to each successive lambda over W* must itself have a typing as a subject, with its actual marked domains. Using a canonical domain in that product's subject would give the wrong saved expression. We address this below.

### Introduce the telescope at once

Use one additional rule for a nonempty block of **consecutive live lambdas**. Its syntax is the ordinary nested labelled syntax.

* Write Aᵢ for the annotation vector and Aᵢ′ for the vector declared and used in the assigned product at each position. Require Aᵢ ≤ Aᵢ′. Take a weak sort proof of each zeroth Aᵢ in the scope of the preceding groups at Aⱼ′.
* In the final scope use a strong typing of the last body at B and a weak sorting of B. Choose rules from the inside out forming the successive products from those sorts. The assignment is the telescope of products on Aᵢ′ ending in B.
* Record the annotation decorations and the last body. Save only the terminal B, at the last binder. Use empty fields at the preceding lambdas. A contraction dropping an empty field uses the same substitution as one dropping a nonempty field.

This rule has the same inference theorem. Substitution works in successive scopes. For subject reduction anywhere in the retained block preserve its assignment. At a step in a written annotation move the corresponding declared annotation as above. Reinterpret all the subsequent premises in order by label conversion at that one group and restore the product assignment by conversion. At the terminal body use its own step property. There is no other possible contraction inside the block until an application consumes its first lambda. At such a consumption use strong inversion at the first product exactly as in test four. The block premise gives, after substitution, either the shorter block with all the remaining data or the strong terminal typing. Its assignment is the instantiated return of the block. Apply the return comparison to restore the requested result. This also verifies the exact decoration assertion, since the first field of a block of length greater than one was empty.

In inference obtain the annotation sortings successively in R using the equal supplied erasures and extend by the single ordinary variable each time. At the end infer the body assignment and follow its reductions in the terminal saved typing. As in the previous proof this uses a reduct of a proper subterm of the decoration. Now form all products and introduce from the inside out, leaving every written domain **unchanged**. The answer is a reduct of the assigned product by reductions in the terminal codomain alone. The interior products require no independent descent at a changed domain. This justifies exactly the rule needed at B. It applies also after an arbitrary partial supply to the block.

### Completing the proof

Use the block over W* in B, sorting the actual canonical annotations as above. The terminal sorting comes from p:H and (X[ρ])°:e. For r‡ use the canonical proof of C for its closed annotation and F at C‡. Applying F to the earlier q* gives V by the strong typings of test five. V has a weak sort proof using the actual live i at H and G:e. The latter proof comes from the canonical specialized proof of (X[ρ])°:e in W* by substituting exactly those q*. The return no longer needs the opaque comparison of test five. This proves both strong typings. The only labelled reducts of V are along the two steps to G. All three erasures reduce to |G|, which is convertible to Y′. Join with Y′ and lift the path from Y′ on its entirely live copy. This proves V ≼ (Y′)⁺, since there are no remaining local variables. It gives the claimed weak change for the call.

For precision about termination, the decorations inserted for each q* are irreducible. Outside their copies every application in the specialized proof of G was frozen. Thus its decoration is irreducible too. The live i's in the return of r‡ can take only the two displayed steps. In the call, a contraction at r‡ inserts B at the one use of F in the body. The application spine over W* now has a finite fixed number of arguments. Each consumption substitutes a normal q* into the block. All preexisting applications in each written annotation, in (X[ρ])° and in M are frozen. In any of these fields a copied live lambda from q* cannot meet a live application from the surrounding expression. This also holds for the canonically saved fields of M. The remaining live pairs in the block can only be the two applications at w_d in the body or the two at p in the saved field. Each receives an identity, takes at most two steps and returns its last operand without duplication. This reasoning permits reducing inside the block before all the arguments are supplied. Any live lambda prefix on M is unapplied until a further spine is supplied. These bounds and irreducibility of all other fields prove strong normalization for the decorated call, including steps in the saved fields.

### Supplying the actual local variables

In the cast construction write X = ΠΔ′.Π_:e.X₀ and Y = ΠΔ′.Π_:e.Y₀. Take m to be λΔ′.λ_:e.m₀ and activate that prefix in M. Extend the ordinary target by **the literal specialized declarations**

    (Δ′[ρ])(q) .

They have R sortings, in order, by exact substitution of the composite images into the generic proofs. Use their variables as external names with identity supply and the lookups at the corresponding marked declarations in G. Each erasure is exact. The strong assignment V of the call converts to G. Consequently the spine with these variables and e at the end can be made live. It realizes the entire cast calculation to the marked instance of m₀[ρ] supplied with q*. The decoration is still strongly normalizing. The only additional contracted lambdas are the chosen prefix with variables or e supplied, and the same absence of live applications in the old syntax of M rules out new interactions. This includes every length of Δ′, including zero.

The final assignment erases to (X₀[ρ])(q) and has no labelled steps. At this point the local variables have been replaced by external names, so we can change **weakly** to the fully live Y₀(q) by confluence and their ordinary conversion. There is no arbitrary substitution still acting on the external names. In particular the result is exact at a requested literal sort. The bound variables of any remaining enclosing scope must not be treated as these fixed names without repeating the argument in that scope.

The conclusion is about a single use. Test five keeps the argument's return frozen when the projection is supplied **as an actual to later projections**. Test seven activates it when the projection is **called on the prepared argument**. Nor is an arbitrary actual local context in [C089](../research/claims/C089.md#tests) required to provide the lookups just used.

## Eighth test. Can one marking do both jobs?

No, even allowing arbitrary finite numbers of copies. There is a **single closed projection** of the fifth test with an N argument on which the following two requirements are incompatible for the calculus above.

1. Type the projection strongly at a product giving the declared return with all its computations enabled outside protected products. Require a strongly normalizing decoration of the projection.
2. Supply a strongly typed coherent argument vector at that product, by live application, and enable enough computation for the call to reach a lambda.

This concerns the same marking and the same proof of the projection in the two requirements. It suffices for the second requirement to reach any lambda. No termination condition on the supplied arguments or the resulting call is needed for the incompatibility. Use empty external and local scopes at the start.

### The example

Work in ★ with e = ★. Use the [closed T₀ of C018](../research/claims/C018.md#a-loop-with-a-visible-identity), which has R sort e. By test five take E:e in Z, in N, with E(q) ↠ T₀. Take one more cast, with identical source and target, local suffix v:E and the usual dummy. Thus

    X = Y = Πv:E.Π_:e.e          m = λv:E.λ_:e.e
    C = ΠW.p e (X[ρ])            r = λF:C.F q
    B = λW.w_d (X[ρ]) (m[ρ]) .

All the generic data are normal with the indicated exact proofs. The projection r has the R typing of test five. As raw terms r B reduces to the instance of m[ρ] and so exposes a lambda. Requirement 1 asks for a strong assignment

    ΠF:K.Y*

where K is a vector erasing to C and Y* erases to Y(q) with all bits live outside closed normal products. For multiple copies the protection condition applies at **every representative**. Requirement 2 uses arguments erasing to B. The impossibility proof will not need this last restriction.

Separately these demands are genuine. At N = 1 the fifth test gives the required strong proof in 1 with the specialized marked declaration. The seventh test gives a live typed call reaching the lambda if we permit the other product assignment instead.

### Why a finite decoration cannot supply the comparison

Write A* for the domain of Y*. Each entry erases to E(q). The vector admits, at matching addresses everywhere, the whole ordinary path to T₀ and any finite sequence of unfoldings on its leftmost product domains. This holds because the only protected pieces are closed normal products. In particular its zeroth entry does so on its own. For every natural n there is a reduct of that entry whose erasure has at least n consecutive literal products on the path down the domains. Indeed each C018 unfolding gives three more, ending at the next stage. **Every** subsequent ordinary reduct retains these n products.

Consequently, for any labelled L with

    A*₀ ≼ L ,

the ordinary erasures of the labelled reducts of L have unbounded size. Apply the comparison at the identity substitution to the chosen reduct for each n. No such L can have only finitely many labelled reducts. This argument uses only weak comparison to a **domain**. The unbounded product paths are those of [the earlier depth example](2026-12-14-product-depth.md#no-fixed-point-for-h).

Suppose both requirements hold. The projection's lambda must be live, and all the applications in its body with head F must be live. A frozen root at any of these applications would survive the substitution of the actual F and block exposure of a lambda. Strip final strong changes at the projection. Its introduction gives

    ΠF:K′.R     with     ΠF:K′.R ⊑ ΠF:K.Y* .

The body is an application since the earlier list contains at least i,i. Thus even if a block rule was used it has length one. **R is a saved field** with a strongly normalizing decoration. At the identity substitution we have R ⊑ Y* and Kⱼ ⊑ K′ⱼ for every j. In particular all the actual arguments have strong proofs also at the K′ⱼ.

We must still prove that R exposes a product **with F free**. Exposure after plugging the arguments would not suffice to bound the size of the reducts of R.

### The strongest return of the spine

The body has head some Fⱼ and vectors of arguments erasing to the closed terms of q. Every component is closed by coherence. Start with K′ⱼ, which erases to C and is closed, and successively instantiate the literal product telescope with these vectors. Denote the final labelled expression by V. It contains no F. Each required product is literal because the erasure before instantiation had all the W binders explicitly.

The given strong body proof gives both a strong proof of this very body at V and V ⊑ R. Induct on the spine. At the variable strip the trailing strong changes and use lookup. At each live application the preceding literal product is related by ⊑ to the one actually used, by the induction hypothesis. Compare these two products without any steps. Change the strong argument proofs contravariantly to the literal domains and apply to obtain the literal instantiated return. The forward return comparison survives substitution of this vector. Compose with any final strong changes. No frozen-root change at a spine node is available. This proves the assertion.

Substitute the actual argument proofs at K′ in the recovered strong body proof at V. The result can reach a lambda. To see this even if the given computation reduced components before consuming r, contract the outer pair first. By confluence its contractum and the reached lambda have a common reduct, necessarily a lambda. The strong step property therefore gives a lambda strongly typed at **the same V**. Strong inversion on a live lambda forces a labelled product reduct of V by condition 3 of test four.

There is one more possibility to consider here. The lambda reached could be frozen. A frozen lambda permits strong changes by ≼ alone. With no external names these also preserve product exposure, since a matched erasure of a product reduct is a product. Thus in either case V has a labelled product reduct. The path is on a closed expression unchanged by the substitution, so it works in the original scope with F free. From V ⊑ R we obtain a product reduct Πv:L.D of R there.

Now R ⊑ Y* implies A*₀ ⊑ L₀ and in particular A*₀ ≼ L₀. This is impossible. The saved sorting of R can follow the path to the product, and its decoration has only finitely many reducts, by finite branching and strong normalization. The zeroth annotation L₀ likewise has only finitely many labelled reducts. More directly every one of its steps on its own must be simulated inside the zeroth domain decoration by the subject reduction property of the sorting premise. We use the **individual** zeroth entry here, without requiring that its other copies can follow it. Thus the size bound contradicts the domain calculation.

This obstruction uses a fixed final cast and is independent of the width, the internal markings of its supplied arguments and the number of administrative steps taken. It does not rule out choosing, for each finite demand, a different marking which allows **less** computation in the requested return. In particular it cannot refute EP. It is a reason to distinguish the finite computations actually required in a domain from all possible computations on its raw syntax.

### Check on the unboundedness used above

Here is a second Lean stdin check at the same base and settings as test six. It does not take the labelled inference theorem as an axiom or prove it. It checks the ordinary quantitative fact for **every** predicate K supplying the further reducts and any starting point reducing to the C018 seed. In the application K means erasure of some labelled reduct of the individual L₀. Both the imported typing of the seed and the new theorem reported only `propext` and `Quot.sound`.

```lean
import FrontierResearch.Certify
namespace FrontierResearch.Individual
open Tm Loop

def depth : Term → Nat
  | pi A _ => depth A + 1
  | _ => 0

theorem stays {a b : Term} (r : Red a b) : depth a ≤ depth b := by
  induction r with
  | refl => exact Nat.le_refl _
  | trans _ _ x y => exact Nat.le_trans x y
  | pi _ _ x _ => exact Nat.succ_le_succ x
  | _ => exact Nat.zero_le _

theorem grow (n : Nat) {c h : Term} (l : Left c) (r : Right h) :
    ∃ t, Red (call c h) t ∧ n ≤ depth t := by
  induction n generalizing c h with
  | zero => exact ⟨_, .refl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,p,k⟩ := ih (nextLeft l) (nextRight r)
    refine ⟨_, (unfoldCall l r).trans
      (.pi (.pi (.pi p .refl) .refl) .refl), ?_⟩
    exact Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_succ_of_le k))

theorem unbounded {a : Term} (r : Red a seed) (K : Term → Prop)
    (ans : ∀ t, Red a t → ∃ w, Red t w ∧ K w) (n : Nat) :
    ∃ w, K w ∧ n < depth w := by
  obtain ⟨t,h,g⟩ := grow (n+1) left right
  obtain ⟨w,p,k⟩ := ans t (r.trans h)
  exact ⟨w,k,Nat.le_trans g (stays p)⟩

#check Certify.typed
#print axioms Certify.typed
#print axioms unbounded
end FrontierResearch.Individual
```

### Extent of the obstruction and next question

In fact it suffices that the individual zeroth target domain admit reducts of unbounded retained product depth, as noted in independent review. If the saved decoration of R has a maximum b on the depths of the relevant individual domain replies, the same argument already forbids a lift permitting depth b+1 in that target entry. There is no uniform upper bound b over all possible proofs in the argument.

These ordinary proofs were independently reviewed in groups of tests 1–5, 6–7 and 8. The only formal checks new here are the two stdin experiments. The generic projection construction relies on the indicated ordinary N representation, and the last impossibility uses only its existence for the particular C018 seed. No classification by head pattern is assumed. An accessible typed computation to the first product of an ordinarily sorted ready term at its literal sort would exclude that instance of [the two-branch condition](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). This is different from checking for that pattern as a necessary sign of loss. The [paired-binder test](2026-12-14-head-test-limit.md) still prevents such an inference about general failures.

**Historical EP remains open.** The printed direction remains separately refuted. Can one assign **only finite requested reductions** to the negative domains, allowing their bounds to grow with the observation, while retaining a coherent supply to the projection and a typed computation of its argument? The actual changed declarations in the original transport problem remain outside the exact local specialization in test seven.
