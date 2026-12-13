# Identity supplies and open codomains

13 December 2026 · TLCA-23-blocked-calls · [Issue 67](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/67)

**Partial result.** [Q044](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0a65950090c1bc82af386dcdef580ebc0370f063/research/questions/Q044.md) remains open. In each fixed specification, universal typed accessibility of `Blocked` is equivalent to **no typed first edge**. A single such edge would force an infinite sequence of disagreements between first products of convertible expressions, in one context. It would also require a particular identity already in the source.

There is a separate necessary occurrence for **full** [Q038](../research/questions/Q038.md), including conversion alone. In the original term an older lambda parameter u must be applied to a younger h and another argument. At u the open domain must be unready while the open codomain is ready. Both necessary occurrences can coexist with exactly one actual move. The old typed loop has no active edge anywhere.

These are ordinary proofs with scoped Lean proofs. The tests include ★:★ with (★,★,★), where the active sort has a one-step odd return, outside the [Q034 graph hypothesis](../research/questions/Q034.md). There is no inference here from a bounded search.

## Question and route

Start with a finite ordinary judgment Γ D W : T in an arbitrary pure type specification. Do not assume uniqueness of assigned types or sorts. Use the [original problem](../research/problem.md) and [first-round definitions](wrapped-calls.md#2-necessary-conditions-on-an-infinite-chain). The plan was to store the open codomain of a receiver before substituting an identity, then trace any failure of this record during a head computation. Check the typed loop and test the actual selections independently of the auxiliary relations.

Write ⇝ for zero or more head steps, at the root or on the left of an application only. A term is **ready** if it reaches a product this way. The first product is unique and has no further head step. Write →* for compatible β reduction, ≡ for conversion, ↑ for weakening by one variable and I(Y) for λz:Y.z. Substitutions are simultaneous and capture-free. Lifting a substitution under a binder fixes the new variable and weakens every older image.

All relations take the **child first**. `Acc r W` means accessibility from W, with children given by r X W. Failure yields an infinite sequence by classical choice. A typing hypothesis on W imposes no extra condition on a raw step.

* In the first product of W inspect any λh:X.b, anywhere including annotations. A direct use is h a in b. A wrapper is (I(Y) h) a. Follow h through intervening binders. Longer applications count by their initial part. `Move false` selects X as written in both cases. `Move true` additionally requires Xρ ⇝ Y for a variable renaming ρ with a left inverse in the wrapper case. This includes exact weakening. Neither mode contracts a wrapper to make the choice.
* `Report` inspects the given syntax without a head computation. It reports X for a direct use and Y at its use depth for a wrapper. `Project` takes a report in the first product. In the wrapper case this can be a different next term from the actual selection.
* `Need Y W` requires a ready Y and an actual head contraction of (λu:L.b) I(Y) on the way to W's first product. There can be more arguments on the right. `Active` also needs some compatible reduct of the **open** b containing (u v) w, anywhere with arbitrary arguments. `Blocked Y W` means `Active Y W` and ¬`Acc Project Y`.

## 1. One edge is enough for the universal question

Write U(r) for accessibility of **all** ordinarily typed subjects in all contexts of one fixed specification. Then

    U(Blocked)  ↔  U(Project)  ↔  no ordinarily typed W has a Blocked child.

[Projection.lean](../formal/FrontierResearch/BlockedCalls/Projection.lean) proves `equivalence` and `noEdge`. These equivalences quantify over all starts. They do not identify the predicates at a particular W.

**Proof.** Assume U(Blocked). The [first-round record](../formal/FrontierResearch/WrappedCalls/Record.lean) in matching mode exists for every ordinary typing. At a lambda it stores a record for the first product of each request Z whenever `Acc Blocked Z` holds. These requests are exactly the direct and wrapper reports. Generation gives an ordinary typing of each Z, possibly in a larger context. Hence the condition always holds. Induct on the record to prove accessibility of every report. Descend structurally for nested occurrences. At a top request, every projected child of Z is a report in its recorded product, so the induction hypothesis applies. Ordinary subject reduction and `Record.head` give this record at W's first product, using U(Blocked) at W itself. This proves U(Project).

Conversely, an actual supplied identity in a typed head path has an ordinarily sorted annotation in the same context by [Chain.sorted](../formal/FrontierResearch/WrappedCalls/Chain.lean). Thus U(Project) excludes even one blocked edge. No outgoing edge implies accessibility. Consequently one typed blocked edge would entail the existence of an infinite blocked sequence, possibly at a different typed start.

### A larger class of matching steps

Say X is related to Y when, **if** X has first product P, Y has first product Pσ for some substitution σ. The direction matters. The reported product is the instance. There is no requirement on the images. `Via X W` requires such a Y with `Project Y W`. This includes `Project` and every matching move. In particular if Xρ ⇝ Y, determinism gives the required suffix for the product renamed by ρ.

In fact `Acc Project W` implies `Acc Via W` even without typing. Induct on accessibility. For a first Via step to X through Y the induction hypothesis gives `Acc Via Y`. A further Via step from X uses a report in X's first product. By [Report.sub](../formal/FrontierResearch/WrappedCalls/Projection.lean), the same report persists with an appropriate substitution in Y's product. Compose the substitutions to get the same further Via child from Y. This proves accessibility of X. Therefore U(Via) is also equivalent to U(Blocked). Conversion alone does not imply Via, as shown in section 5.

## 2. What must go wrong at the open receiver

For an actual supply (λu:L.b) I(Y) the ordinary type of I(Y) is convertible to Y → Y. Inverting the redex gives L ≡ Y → Y and an ordinary typing of b under u:L. If L ⇝ Πv:D.E then D ≡ Y and E ≡ Y↑. See [Provenance](../formal/FrontierResearch/WrappedCalls/Provenance.lean). The issue is whether we can reuse the first product of **E before substituting for v**.

### When an open codomain is ready

[Trace.lean](../formal/FrontierResearch/BlockedCalls/Trace.lean) defines a finite witness `Hit u b`. Precisely, trace u through either child of an application, lambda or product, adjusting the variable under a binder. End at (u j) a for **a variable j** and any a. Three extra ways to continue are allowed.

1. At λh:X.c with a direct use of h, enter the first product of X.
2. At (I(X) j) a for a variable j, enter the first product of X.
3. At λh:X.c with a separate finite witness `Hit h c`, if X ⇝ Πv:D.E, enter the first product of E under v.

Only finite trees of these rules count. Each extra inspection can be realized in an annotation by compatible reduction. Hence Hit implies the activity test on the open body. We do not use the converse.

**Open product lemma.** For a typed body and a declaration u:L, Hit forces L ⇝ Πv:D.E with E ready. At the endpoint, invert the two applications and the variable. Confluence and head standardization give the first product of L. Product compatibility gives readiness of E[j/v] because it must be convertible to a product. Substitution of a variable here is a renaming, possibly noninjective. Compatible reduction reflects through renaming by pulling back each parallel step. The outer product constructor thus reflects, and head standardization gives readiness of E. A general first argument would not justify this inference. For the remaining rules use generation and ordinary subject reduction, removing weakenings by the same renaming argument.

For a typed open source, the trace reflects through substitution at a protected variable. Only that variable's own image may contain it, and then only as itself. In particular every lifted substitution protects the newest variable. To see reflection, a path to the protected variable cannot enter any older image, even via a reduct. The application nodes leading to it must already exist. A variable first argument also comes from a variable. A direct use of a freshly bound variable reflects. When entering an identity annotation containing the protected trace, the identity cannot be an image. Its body was already its newest variable. At the third extra inspection first reflect the finite trigger for h, then use the open product lemma **before** substitution. At all three inspections the open head paths now exist. Map them through the substitution and use determinism to identify the inspected products. This gives the induction on the trace used by `Hit.reflect`.

### A record and its first loss

[Book.lean](../formal/FrontierResearch/BlockedCalls/Book.lean) defines a finite inductive record `Book`. Require it on each immediate syntactic child. At λu:L.b also require it on

* each first product of a direct or wrapped report requested by this binder, and
* the first product of E if `Hit u b` and L ⇝ Πv:D.E.

A missing head product gives no obligation in the inductive definition. The required paths exist for typed triggers. Call X **covered** if it is ready and its first product has a Book. A record on X itself is a different assertion. A covered term is Project-accessible by induction on the product record.

**Substitution lemma.** Start with a typed source with a Book. Assume all images have Books under every variable renaming. Whenever the image of i is I(Y) and the open source has a Hit for i, require every renaming of Y to be covered. Then the substituted term has a Book.

Induct on the old record. Images lift under binders by composition of renamings. Direct uses reflect and old wrapper requests lift along their occurrences. For a new wrapper about h, both application nodes were present since the fresh h cannot occur in an older image. The only new possibility is an identity image of a variable i at (i h) a. This is a Hit. The extra image hypothesis supplies the needed record there. For the codomain field use reflection of the trigger, the open product lemma and uniqueness of the two mapped head products. The Hit side condition descends to each stored product by the corresponding extra trace rule. This proves `Book.sub`. Variable images give stability under arbitrary renaming for typed sources. There is no recursive appeal to preservation for the newly instantiated typing.

Say X **fails** if it has a Book and is ready but is not covered. For an ordinarily typed failure, choose the first step losing the Book on its finite head path. Removing any trailing arguments leaves a typed redex with the record on the lambda and argument but none on the instantiated body. By the substitution lemma the argument must be I(Y), with Hit for the receiver and Y not covered. The argument record includes a Book on Y. The receiver's codomain E is ready and convertible to Y↑, so Y is ready too. Hence Y fails in the same context. Iterate by classical choice.

At each such `Loss` step the receiver's record **covers E**. No renaming of E's first product can equal Y's first product. Otherwise ordinary sorting of E and renaming stability give precisely the missing record. This excludes even noninjective renaming, while leaving E ≡ Y↑ intact. See [Loss.lean](../formal/FrontierResearch/BlockedCalls/Loss.lean), especially `Split.compare` and `infiniteLoss`.

### How a blocked step forces infinitely many losses

For a term M consider its syntactic subterms, including M, and the open codomain of the first product of each lambda annotation in its syntax, when that product exists. This set of **places** is finite by determinism. We make no decidability claim. If no place has a typed failure, structural induction gives a Book for M and coverage whenever M is ready. At a lambda the requested annotations are subterms. For the codomain field first use coverage of the domain L of the lambda to obtain a Book for E inside L's first product. Generation types E in the extended context. E is a place, so readiness gives coverage. This completes the induction.

Therefore ¬`Acc Project M` for a typed M forces a failure at some place in M. Apply this to the supplied Y in a single typed `Blocked Y W`. There are a context Δ and terms F₀,F₁,… starting at a place in Y such that **every** step Fᵢ to Fᵢ₊₁ is a Loss in Δ. Changing from Y to the place may change the context. The sequence thereafter keeps it fixed. This is [fromBlocked](../formal/FrontierResearch/BlockedCalls/Consequence.lean). It need not trace the initial blocked steps or a chain of Q038 selections. Conversely, we have no proof that Loss forces failure of Project.

The [actual](../formal/FrontierResearch/BlockedCalls/Projection.lean) theorem applies the same conclusion to a typed infinite full Q038 chain if every step from some n onward also passes Via. The tail prevents Project-accessibility at Wₙ. Thus the place can be chosen in Wₙ itself, for **any** such n.

### A weaker obstruction that reflects through substitution

[Checks.lean](../formal/FrontierResearch/BlockedCalls/Checks.lean) drops the Book conditions to get `Mismatch`. Keep the actual supply, readiness, Hit, L ⇝ Πv:D.E with E ready and the failure of every renaming comparison. U(Mismatch) suffices for U(Blocked). For `Skew` just require the first products of E and Y↑ to differ. Every mismatch is skew. Neither is claimed to imply a loss.

[Open.lean](../formal/FrontierResearch/BlockedCalls/Open.lean) proves a useful restriction on Skew. For typed ready M and arbitrary σ a Skew step from Mσ is either the instance of a Skew step from M or comes from a literal identity image at a variable whose **open** declaration already exposes a product with ready codomain. Pull the head step back along M's deterministic path. Reflect Hit at the open receiver. If the argument was a variable, its type is convertible to the receiver type, so product compatibility and confluence give both open paths. If already an identity, those paths give readiness of its annotation. Equality of the compared products before substitution would persist afterwards. Induction on accessibility now permits any images except that identity images in those double-product slots must have Skew-accessible annotations. A single sort slot imposes no restriction on its image.

## 3. Necessary occurrences in the original term

The previous argument inspects generated head states. The following tests apply to the **initial syntax alone**, even in non-normalizing systems.

At each λh:X.b in M mark the variables bound by enclosing lambdas. Leave all other variables unmarked, including enclosing Π binders and free variables of M. In a test substitution σ, unmarked variables must map to variables. Marked variables can have arbitrary images. This overestimates actual substitutions. In particular a successful test for a possible occurrence need not have a typing or occur during computation.

Fix any predicate q on bodies. At this lambda test

    if some allowed σ gives q(b[↑σ]) and makes Xσ ready, then X is ready.

Here ↑σ means lift under h. Call this condition at all original lambdas `Static initial q M`. Define `Walk q` from a ready term to the annotation of any lambda satisfying q on its body, anywhere in **any** head state up to and including the first product. The selected annotation need not be ready.

**Raw theorem.** Static implies accessibility of Walk, without a typing hypothesis. [Source.lean](../formal/FrontierResearch/BlockedCalls/Source.lean)

**Proof.** Store a finite archive on the syntax. At each lambda where the antecedent holds, store readiness of X and archives for **all** its head prefixes, including the starting state. The record permits structural induction on every stored entry.

First show that this archive transports through substitution. A map between two markings must send unmarked variables to unmarked variables. Require archives on its images under all renamings respecting the marks. On lifting under a binder the two new marks are identical and lifting preserves the condition on images. A possible test after substitution composes back to one before substitution, since the two lifted maps compose to the lifted composite. Thus the old X was ready. Each prefix after substitution is an instance of an old prefix by head determinism, up to the product where no further step is possible. Apply the induction hypothesis on that old stored entry. The variable case uses the image hypothesis. This also proves transport through mark-preserving renamings using variable images.

A root contraction now preserves the archive. Its argument replaces a marked lambda variable and has an archive under all allowed renamings. Remaining variables keep their marks. Left steps follow structurally. Build the initial archive by induction on syntax using Static. To store all prefixes of X use the archive already built on X and head preservation. Finally at a selected lambda, any further Walk requires X ready, so the identity substitution witnesses the antecedent. Induction on the stored entries gives accessibility of every next child.

### Identity supplies and matching moves

Take q to mean that the body is the newest variable. A lifted substitution can produce this body only from that very variable. `IdCheck M` therefore tests just the literal identities I(X) in M. Whenever an allowed substitution makes X ready, X must be ready already. An identity supplied in a head contraction is present in a head state, so Walk covers Need. This gives `Acc Need M` and `Acc Blocked M` even for raw M.

For ordinary typing broaden q to include a direct use of the binder. Such a use reflects through lifting by freshness. Its open annotation is already ready by [C040](../research/claims/C040.md). This larger Walk includes **any interleaving of Need and Project**. A wrapper report is the annotation of an identity in the product. Thus IdCheck also gives `Acc Project M`, `Acc Via M` and `Checked M`, meaning that every Need child is Project-accessible. In particular **one typed Blocked edge** requires an I(X) in its source with X unready and Xσ ready for an allowed σ. See [Locations.lean](../formal/FrontierResearch/BlockedCalls/Locations.lean), especially `IdCheck.mix` and `edgeSite`.

### Actual selections including conversion alone

Take q to be `Invoked`, a direct or wrapped call of h. Then Walk covers `Move false`. Suppose an ordinarily typed M fails accessibility for this full relation. A lambda in M must fail Static. Its X is unready, so its body has neither a direct nor a wrapped call by ordinary generation and [Wrap.ready](../formal/FrontierResearch/WrappedCalls/Occurrence.lean). A direct use cannot be created. Therefore the **same** substitution that makes X ready creates a wrapper.

Trace the wrapper back through lifting. Neither application node containing the fresh h can come from an image, nor can h itself. A lambda already at the wrapper position would have been an identity already. Thus the original body contains (u h) a for a variable u older than h. The image of u is a literal identity. Bound variables below h are fixed by lifting. Free variables and Π parameters of the original source can only be renamed. Consequently u is bound by an **enclosing lambda in M**.

Write L for u's declared type in the context immediately before h. Invert the open call. Then

    L ⇝ Πv:F.G,     F ≡ X,     F unready,     G ready.

Indeed the head product is given by generation, the argument gives F ≡ X, and the open product lemma gives readiness of G. Remove any intervening weakenings by inverse renaming on the relevant paths and conversions. A product reduct of F would give one for X by confluence, contradicting the failure of Static. [Contact.lean](../formal/FrontierResearch/BlockedCalls/Contact.lean) proves this as `original`. The recovered substitution is a raw witness. The declaration is checked before substitution.

For an infinite matching chain both the identity test and the actual selection test must fail at every stage, by the inclusion in Via, the inclusion in full moves and ordinary typing of each selected term. There is no claim that the two occurrences coincide, or that the latter test is necessary for a blocked sequence on its own.

## 4. Substitution and recursive programs

### A least possible failure

Call M **clean** if every raw report in M is Project-accessible. An **input** is clean and, if it is itself I(Y), Y is also Project-accessible. For a typed, ready M, substitutions by inputs preserve Project-accessibility provided the images remain inputs under renamings with left inverses. Cleanliness transports even without readiness. Typed inputs remain inputs under every renaming.

**Proof.** Map the old head path to obtain the new first product. A report either lies inside an image, is a substituted old report, or uses a newly supplied identity from an image. In the first and third cases the input condition works directly. In the middle case generation gives ordinary typing and readiness of the old report. Induct on its accessibility, lifting the substitution as needed. Apply the same split in the raw syntax for cleanliness. Renamings are substitutions by variables. For the extra test on an identity use reflection of readiness through renaming. [Transport.lean](../formal/FrontierResearch/BlockedCalls/Transport.lean)

If U(Blocked) fails, choose a smallest typed failure M for Project over **all contexts and types** of the same specification. Count one node for each application, product or lambda, including in annotations. Variables and sorts count zero. Then

* Every typed term of mass at most that of M is an input, since the requested annotations are strictly smaller typed subterms.
* If M = Nσ with N typed and ready, then mass(N) ≥ mass(M), even without typing σ. At each used variable the lifted image is a typed subterm of M, of at most its mass, and hence an input under every renaming. Undo the intervening shifts by precomposing a renaming with predecessor maps. Pad all unused images failing this condition by variables. The instance is unchanged, so the transport lemma rules out smaller N.
* Suppose M = f a and a has positive mass. Given ordinary f : Πx:A.B and a : A in the same context, A is ready, a reaches a lambda, and the open term f↑ x reaches x applied to at least one argument.

For the last point, follow the head path before substituting a for x. A step that does not pull back requires x itself or a spine headed by x. If the open term already exposes a product, the preceding size inequality fails. If it reaches bare x, the first product comes from a, which is strictly smaller and accessible. The remaining nonempty spine requires a lambda from a and readiness of A by ordinary typing. [Minimal.lean](../formal/FrontierResearch/BlockedCalls/Minimal.lean) · [Handler.lean](../formal/FrontierResearch/BlockedCalls/Handler.lean)

### An entire class of loops

Let Uᵢ be open terms with first variable f:L. Require ordinary typing and no literal identity anywhere in U₀, including annotations. Assume for every i

    Uᵢ ⇝ f Uᵢ₊₁.

Use any ordinary g = λX:s.b of type L, with literal sort s, and put Wᵢ = Uᵢ[g/f]. Test b **open**, with X still a variable. These three conclusions are separate.

| Open hypotheses | Conclusion for every i |
| --- | --- |
| b clean and Project-accessible | Wᵢ Project-accessible, hence accessible for Via and matching moves |
| The preceding tests and Checked b | Checked Wᵢ, hence no outgoing Blocked edge |
| b accessible for full moves and every actual selection visible in raw b accessible for full moves | Wᵢ accessible for full moves, including conversion alone |

For the first two rows, IdCheck b suffices. For the last, Static with the direct-or-wrapped body predicate on b suffices. In these tests X is free in b. In particular the test on the handler body can succeed even when putting the handler inside the program would make a new identity annotation ready.

**Proof.** Typing and absence of literal identities propagate to every Uᵢ by ordinary subject reduction and generation. Substitution cannot turn the body of an existing lambda into its newest variable unless it already was that variable. Thus an identity-free seed stays identity-free along its open head path. Every raw report in an open Uᵢ is direct and its annotation is itself identity-free. [Direct descent](../formal/FrontierResearch/DirectDemand.lean) gives cleanliness and the corresponding full-selection property. See [Pure.lean](../formal/FrontierResearch/BlockedCalls/Pure.lean).

If any Wᵢ is ready then b is ready open. Indeed Wᵢ ⇝ g Wᵢ₊₁ ⇝ b[Wᵢ₊₁/X]. By the head-path argument above, the open b can expose a product or reach X, but cannot apply X since a sort is unready. If it reaches X then every Wⱼ reaches Wⱼ₊₁ by a **nonempty** head path. Determinism contradicts the finite path to a product. This proves `handlerReady`. Unready Wᵢ have no moves or supplies.

For projections, cleanliness of b makes g an input. At its outer binder a direct report could only be the sort, and a wrapper there would contradict readiness of that sort. Transport cleanliness into Uᵢ. The Wᵢ cannot themselves be literal identities since they head to applications. Thus they are inputs, and transport at the ready b gives the first row. [Engine.lean](../formal/FrontierResearch/BlockedCalls/Engine.lean) uses the more general `handlers` lemma. It allows varying bodies with a strict head path at each unfolding, typed input tails and both open typing at a sort parameter and Project-accessibility for each body. When a body returns its variable, continue with a strictly shorter remaining path to the product.

For outgoing supplies, before the call of g no ready identity argument can appear. The open program was identity-free and g itself has a sort annotation. The contraction of g supplies Wᵢ₊₁. For later supplies pull the prefix back into the ready b. An old identity I(Y) has accessible annotation before substitution, either by Checked or because Y was unready. If its instance is ready, Y itself was ready or reached X. Apply transport in the first case and the first row at Wᵢ₊₁ in the second. This handles even annotations that were neutral before substitution. [Outgoing.lean](../formal/FrontierResearch/BlockedCalls/Outgoing.lean)

For full moves track accessibility of the **actual** selections. With nonidentity images a new wrapper about a fresh binder is impossible. A selection therefore comes from an image or from a substituted old selection. Old selected annotations are ready by typing, so the same induction works with accessibility for full moves. In a productive run g is not an identity since b is ready. The Wᵢ are not identities either. Apply this argument first to the raw selections in Uᵢ[g/f], then at b with Wᵢ₊₁. No comparison of X and Y in a wrapper is needed. [Full.lean](../formal/FrontierResearch/BlockedCalls/Full.lean), `fullTransfer` and `fullEngine`

[Indexed.lean](../formal/FrontierResearch/BlockedCalls/Indexed.lean) instantiates Uᵢ by the [C018](../research/claims/C018.md) program open in f. The seed has an R proof in f:★ → ★ and contains no literal identities. The two explicit head computations give the unfolding at every i. Thus `indexedTests` in Full applies to every closed ordinarily typed λX:★.b of type ★ → ★ with the corresponding open test. It makes no assumption of normalization of the recursive program.

## 5. Controls in ★:★

All examples below have Lean proofs. The nontrivial seeds have closed R typings, hence ordinary typings. Write B = ★ → ★.

**Existing infinite supplies.** In the [discard loop](../formal/FrontierResearch/WrappedCalls/Loop.lean) the operator takes X:★ and returns (λu:X → X.F) I(X), where F is the fixed product with a call at B. [completeLoop](../formal/FrontierResearch/BlockedCalls/Control.lean) checks **all** possible supplies at every Tᵢ. The only Need child is Tᵢ₊₁. The open unfolding without the operator is identity-free. Substituting this operator cannot create a ready identity argument along that prefix, and the next argument Tᵢ₊₁ is an application. The last receiver ignores u even under compatible reduction by `Loop.ignored`. There is no Active child, so each Tᵢ is Blocked-accessible. The only actual full selection is B, which has no successor. The unfiltered Need induction still fails.

**Two actual supplies.** The earlier [untyped substitution](../formal/FrontierResearch/DemandTest.lean) tried supplying I(X) directly to u:X → B with X still neutral. Instead put

    S = λZ:★. λc:((Z → Z) → ★). c (I(Z))
    R₀ = λX:★. λu:(X → B). Πk:((X → ★) → ★). k (λh:X. (u h) ★)
    M(Y) = S Y (R₀ B)
    B′ = Πr:★. I(★) ★

[Example.lean](../formal/FrontierResearch/BlockedCalls/Example.lean) checks both M(B) and M(B′). Each has the two original occurrences of section 3. The supplier contains I(Z) at an unready variable. The receiver contains (u h) ★ with X unready, and u has codomain B. In the head computation the receiver is specialized at B **before** u receives I(Y). The first product is

    Πk:((B → ★) → ★). k (λh:B. (I(Y) h) ★).

| Y | Supply | Actual next annotation | Further moves |
| --- | --- | --- | --- |
| B | Active | B, matching | None |
| B′ | Mismatch, hence active | B, full only, fails even Via | None |

Both inputs are Blocked-accessible. In the second case B′ →* B by reducing under Π, but the two first products differ. B is closed and has no substitution instance other than itself. The proof checks every report, so another report cannot rescue Via. Conversely Y = I(★) B in the same final product reaches B by a head contraction. The call fails the first-round directional test but Via holds. See [opposite and conversionOnly](../formal/FrontierResearch/BlockedCalls/Checks.lean). These failures distinguish the sufficient tests from actual nontermination.

**Arbitrarily many mismatches.** At every n ≥ 0 the [C020](../research/claims/C020.md) finite stages Wₙ₊₂ to Wₙ₊₁ pass Mismatch **and** give an actual matching selection. The receiver codomain's product even reduces to the supplied first product. They are unequal after every renaming. Each start is Need-accessible and Blocked-accessible. This rules out bounding the number of disagreements by a constant independent of the start. It gives no infinite sequence from one start. See `unequal` and `finiteMismatch` in Checks.

## 6. Remaining question

Can one typed failure in a fixed context sustain the sequence of **Loss** steps from section 2? Ruling out these sequences would settle Q044 positively. The open codomain record does handle equal first products and renamings. Conversion to a common reduct can still erase an occurrence, so the present proof cannot transport that record in general. A sequence of mismatches, even infinite, would still have to meet the missing-record conditions. Even an infinite Loss sequence alone has no proved converse to Q044.

No typed infinite Blocked sequence or general accessibility proof was obtained. There is no resulting Q038 or [Q036](../research/questions/Q036.md) witness. Historical postponement still asks for Γ R m : A or Γ R m : B with Γ R A : s and **A →* B** from Γ D m : A. These results leave that question open. They use ordinary subject reduction, with no assumption of subject reduction for R.

## Reproduction

Verified main at claim was `709d0ebafd00a586b90e6f0bba708c5a404ef2a6`. This branch uses the first-round dependency through `7d52530fa1e10fed0c97c2b7a7bbacf02444b3e9`. The [scoped checker](../experiments/blocked-calls/check.py) and proofs are pinned to `f885458397c24ffe7b0ef656c67c6647fb4008f2`. Run from a clean checkout with Lean 4.33.1 and Python 3.12.5. Choose a fresh output directory outside the checkout.

    export LEAN_NUM_THREADS=1
    python3.12 experiments/blocked-calls/check.py
    python3.12 scripts/reproduce.py --output /tmp/tlca23-blocked-reproduction

The [scoped receipt](../results/blocked-calls/replay.json) records the fresh build, the digest of whitespace-normalized `#check` output for 96 public theorems, exact per-theorem axiom checks and fresh kernel replay from `FrontierResearch.BlockedCalls.Full`. That root imports all 20 scoped modules counting itself. The checker lists the exact axiom groups. It rejected a deleted inventory entry, changed signature, substituted `sorryAx` and omitted audit in separate checks on the readback. The control proofs have no random seed or search cutoff. A bounded failure would be UNKNOWN.

The repository command checks infrastructure and its experiment manifest separately. The scoped Lean proof is outside the shared audit and imports on this branch. See [issue 67](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/67) for the final revision, repository checks and release. Shared records and integration remain with the lead.

## 7. Follow-up on fixed-context losses

13 December 2026. Start at the proof and handoff in `0c5d647`. Keep exactly `Loss P Γ Y M` and ordinary D. First reduce the infinite-sequence question to the existence of a single finite typed start with a Book but no Book for its reached product. Try to locate the transition in the original typed syntax, keeping the open declaration of a supplied argument and its specialized type distinct. Test a construction in ★:★ and check the real Blocked and Q038 requirements independently if a sequence is found. Test positive and negative controls and keep any bounded failure UNKNOWN.

### Plan for the higher-order case

Generalize the earlier sort-parameter program to a closed recursive term of any type, used inside a context that can call it. Compare a real head computation with a finite unfolding ending at a fresh variable. First show the latter can expose a product at sufficient depth by counting actual head steps. Then put the residual recursive term back, under the original typing. Show that expanding only some closed applications, even beneath binders, cannot repair a missing product record when those applications themselves have Books. Check this on a recursive function where exposing a product requires calling the function passed in. The target is an unbounded implication. A few successful truncations alone would not justify it.

### Result and scope

**Existence is still open.** The statement in section 6 about the missing converse is superseded for the existential question. The new result makes the following three statements equivalent.

1. In some pure type specification, some ordinarily typed start admits an infinite Loss sequence with one fixed context.
2. In ★:★ with (★,★,★), there is an infinite **Blocked** sequence of closed types, all D-sorted at ★.
3. In that same one-sort system, there is a closed product P with ∅ D P : ★, P →* (★ → ★), and ¬`Acc Project P`.

Here 3 uses **weak** normalization to one prescribed type. The reduction may erase a subterm. It need not bound the reductions of the subterms inspected by Project. Statement 3 is [`simpleTarget`](../formal/FrontierResearch/BlockedCalls/LossChain/Normal.lean) together with the [sort reduction](../formal/FrontierResearch/BlockedCalls/LossChain/Collapse.lean). The forward construction also gives failure of Project-accessibility at the initial closed type. For any sequence as in 2 this condition holds after dropping its first term, by the Blocked edges. In the first statement the context stays fixed throughout the sequence, but we do not prescribe it. We can translate a given sequence into a Blocked one in the same one-sort context before closing it. The reverse route can start in another context. Neither direction gives an infinite Q038 chain.

### One local defect suffices

For a **given** specification P and context Γ, write `Run P Γ r` for a sequence W with an ordinary typing of W₀ in Γ and r Wᵢ₊₁ Wᵢ at every i. Then

    Run P Γ (Loss P Γ)
      ↔ ∃ Y T, Γ D Y : T and Fails Y
      ↔ ∃ L b Y, Split P Γ L b Y.

In fact any one Loss edge, even without a typing of the head prefix, gives the second line. The redex has its own typing in Γ. Generation at its identity argument types Y at a sort in Γ, and the supplied, ready and missing fields of Split give Fails Y. Section 2 gives the sequence from that one failure. This also proves the equivalence with a single Split even if its contractum has no head path to a product. It is the **child** that supplies the new start. The negative field in Fails is unbounded. This equivalence supplies no decision procedure. [Fixed.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Fixed.lean)

Erasing all sort names preserves each Loss with the same redex, binder indices and argument positions. Relate two terms by `Shape` when their only possible differences are sort labels. In either direction a step has a matching step by substitution, and direct uses, literal wrappers and finite Hit witnesses transport. For the extra inspections in Hit, match the given open head paths. Induct on the Book on one side. Pull the requests, triggers and product paths on the other side back across the symmetric relation. The induction hypotheses give precisely the products needed there. Thus presence **and absence** of a Book are invariant, including after the contraction. The ordinary typing is carried forward by [Collapse.typing](../formal/FrontierResearch/Collapse.lean). This proves `eraseLoss`. The converse for the universal question is inclusion of the diagonal system, with a lifted singleton if the sort universe changes. [Shape.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Shape.lean) · [Collapse.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Collapse.lean)

### From Loss to actual Blocked steps

This supplies an existential converse to section 2 in ★:★. One cannot simply read the extra codomain entries as ordinary reports. We make them visible by adding expressions to annotations. Each added expression reduces away.

Write `Coat m n` for the finite translation in [Probe.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Probe.lean). Copy variables and sorts, and translate applications and products componentwise. At λu:L.b, recursively translate L,b to X,y.

* Leave the binder as λu:X.y if the open body is quiet. This means no lifted substitution into b gives a Hit at u. For an ordinarily typed open body, absence of the original Hit suffices by `Hit.reflect`.
* Otherwise use L ⇝ Πv:D.E and E ⇝ Πa:F.G. Translate the latter product to Z, using the **extra premise of the original Book** at this lambda. Z is a product, say Πa:F′.G′. In place of X use the following annotation, with fresh binders and the indicated weakenings implicit.

      q = λv:D. λk:Z. λa:F′. k a
      K = the product type of q
      X′ = ((λw:K. I(★)) q) X

  In particular X is an argument at its original depth. X′ ⇝ X in two steps. The binder k in q reports Z by a direct use at precisely the depth of v. We require b ≠ u at such a marked binder. The Hit implies this inequality.

**Typing and transport.** Build the translation by induction on the finite Book, using generation and ordinary subject reduction to type the extra product in D :: Γ. Weakening types k a, and the diagonal rule sorts the products for q and K. The changed domain reduces back to L. For the translated body use the identity substitution between contexts, converting the newest declaration back to L. In an application the translated argument reduces to the old one, so ordinary conversion restores the original assigned result type. The construction preserves the given typing exactly. No new record is requested from a reduct outside the original induction. [Build.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Build.lean)

The raw relation permits arbitrary expressions at the erased type and binder positions K,D,F′ of the displayed probe after substitution. This is needed since the left and right substitutions can differ. The translated copy of the product Z must still be related to the original product under the lifted maps. Quietness persists by composition. A body different from the newest variable stays different under lifting by freshness. Thus the relation transports through any pair of pointwise related substitutions. Head steps match one for one since none enters annotations. Literal identities remain literal. Direct uses and wrappers persist, including under a marked annotation by following its final argument. Every translation reduces compatibly to the source. [Transport.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Transport.lean)

**Recovering the Book.** Suppose m is ready, Coat m n and `Acc Project n`. Induct on this accessibility. Match the path to m's first product. Recover a Book for that product structurally from the induction hypotheses on reports in the translated product.

* Each old direct report persists, with a possible two-step prefix X′ ⇝ X. Each wrapped report persists with the translated **identity annotation** at the use. Matching the corresponding head paths gives the requested Books by the induction hypotheses.
* For the extra entry, a quiet binder rules out its trigger by the identity substitution. At a marked binder the new direct report is the translated first product of the open codomain. Determinism identifies both original head products. Use the induction hypothesis at this report with the zero-step path.

Hence m is covered. This argument uses no Book hypothesis after the initial translation. In a Loss step from m to Y, the translated head contraction supplies I(Z) with Coat Y Z. The translated open receiver body reduces back to the original one, so the original Hit still gives activity by compatible reduction. If Z were Project-accessible, recovery would cover Y. This is exactly `Blocked Z n`. [Recovery.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Recovery.lean)

**Coherence.** Translate the first typed failure once. Choose each next translated term at the actual supply just found. For an arbitrary sequence W, its first child W₁ has a Book and a sorting in the original Γ. Starting there gives Zᵢ with Γ D Zᵢ : ★, Zᵢ →* Wᵢ₊₁, ¬`Acc Project Zᵢ` and `Blocked Zᵢ₊₁ Zᵢ` for every i. This is [`tail`](../formal/FrontierResearch/BlockedCalls/LossChain/Sequences.lean). If the very first start already has a Book and fails, [`translate`](../formal/FrontierResearch/BlockedCalls/LossChain/Sequences.lean) also gives a sequence from an expansion of that start. We have no pointwise implication that the unmodified Wᵢ themselves admit those Blocked steps.

### Closing the context and prescribing the normal form

The [closing argument](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean) uses a closed R inhabitant H of ΠT:★.T. In the C018 construction take Δ x = E x → (ΠT:★.T), drop F from the body of h₀ and take the same initial call. Under h₀'s binders c Δ y has type Δ (d x) and accepts S c, now returning the desired type. The remaining C018 checks are unchanged. `inhabit` checks this syntax using the sound R certificate checker. We require no reduction of H to a value.

For any typed context construct an ordinary substitution into the empty context. At a new declaration x:T, the old substitution σ sorts Tσ, so choose H (Tσ) for x. Weakening of the older declarations gives the remaining lookups. Apply this **one substitution** to the entire translated sequence. Ordinary substitution preserves sorting. The existing `Blocked.sub` preserves the exact edges, and `reflectProject` preserves failure of accessibility in this direction. We use closure *after* translation. Substituting for an arbitrary variable j in (u j) a can destroy the variable-argument test in Hit. No closure lemma for Loss under general substitutions is used here.

For the final reduction write B = ★ → ★. Given a closed D-sorted M failing Project-accessibility, take M ⇝ Πx:A.C. Such a path exists since otherwise there are no Project children. The open term k (H A) is typable at k:M. Let R be the product type of λk:M.k (H A). Form

    D₀ = (λw:R.★) (λk:M.k (H A))
    Y  = Πr:D₀. ★.

Then Y has sort ★. One contraction in its domain gives B. Its first product is Y itself. The direct call of k reports M without any reduction in Y, so Y also fails Project-accessibility.

Conversely, given **any** such closed product Y reducing to B and failing Project-accessibility, use the fixed receiver

    out(u) = Πk:((B → ★) → ★). k (λh:B. (u h) ★)
    put(Y) = (λu:B → B. out(u)) I(Y).

Ordinary conversion gives the required type to I(Y). The supply is active, so this gives one typed Blocked edge. Section 2 now gives a Loss sequence in some fixed context. [Normal.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Normal.lean) proves both `normalized` and `simpleTarget`.

This construction also checks the limits of the implication. In this conditional example the **only** possible Need child of put(Y) is Y. It is a literal product and cannot supply another identity by head evaluation. Thus put(Y) is Blocked-accessible. It has **no Loss edge** since a Book on the product Y would cover Y. The displayed Q038 wrapper selects B, which stops. Other selections may be inside Y. We prove that one actual selection exists, with no claim about termination of all the other selections in this conditional construction. The existence of the requisite Y remains unknown.

### Which recursive programs can fail

Consider any fixed specification. Let Wᵢ, Gᵢ be closed in the sense of invariance under every substitution, and assume

    Wᵢ ⇝⁺ Gᵢ Wᵢ₊₁,     Book Wᵢ for each i.

The head path must take at least one step. We allow any type at the recursive input. Write C for a term with a distinguished free variable, and use the following finite terms, keeping every older variable in place.

    M      = C[W₀]
    U(i,0) = z
    U(i,k+1) = Gᵢ U(i+1,k)
    Nₖ     = C[U(0,k)]       with z a fresh variable.

At a given k, the typings to check are Γ D Wₖ : L and Γ,z:L D Nₖ : T. They are hypotheses, since a use of conversion in the original application can depend on the concrete tail.

* **One successful trial.** At any k with those typings, coverage of Nₖ gives coverage of M.
* **Eventual failure.** If M is ready and lacks coverage, every sufficiently deep Nₖ is ready. At all such depths with the indicated typings, Nₖ lacks coverage too. If C has an ordinary typing and a Book, and all Gᵢ have Books, every such Nₖ then fails and gives an infinite Loss sequence in Γ,z:L.

The first assertion rules out M as a failing **child** in an infinite sequence. Coverage of the final product alone does not check every earlier head state of an arbitrary starting term.

**Why a finite depth suffices for readiness.** [Approximation.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Approximation.lean) relates two terms at budget k. Copy syntax componentwise with the same budget. At zero allow an arbitrary pair. At k+1 allow a nonempty head path on the left to a term related to the right at k. This relation is downward closed in k, respects renaming and respects related substitutions, by induction using the β substitution law.

When the left side takes one head step with positive budget, we can advance both sides by zero or more further head steps to a pair at the preceding budget. If an unfolding was chosen, its first contraction agrees with that step by determinism. Otherwise match a root step by substitution, or lift the induction on the function part of an application. A literal product at positive budget must face a product. Induct along the given finite path to a product, allowing any head suffix as the starting point. One more than the length of the path suffices. Wᵢ and U(i,k) are related at k by construction. Insert this pair into C, weakening M to keep the fresh slot. This proves the eventual readiness assertion.

**Why coverage transfers back.** In [Delay.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Delay.lean), `Later m n` copies syntax componentwise, with one extra possibility at an application on each side. A closed application m with a Book may reach a term t by head steps with Later t n. This is an inductive relation. It models selected expansions, even inside annotations. It respects substitution since the hidden left applications are closed. Every right head path has a matching left head path ending at related terms. Use induction on the relation for one step, first consuming any such hidden prefix, then match the root by substitution or lift a function step.

Suppose n is typed. A direct use or a wrapper of a tracked variable in m cannot come from a hidden closed application. The inner part of a wrapper with a free variable argument cannot be hidden either. A Hit cannot come from a hidden application, since a closed term has no free use even in a reduct. To transport the extra inspections, use the ordinary typing of n to obtain the right head products. Match those paths on the left. Determinism identifies them with the products already prescribed by the left witness. This proves `Later.hit`. Now induct on the Book of n. At a hidden application use its supplied Book. Otherwise, for each left request or trigger use its right counterpart, the matched head products and induction. This gives a Book for m. Matching the path to a first product similarly gives `Later.covered`. [Products.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Products.lean)

Finally close only the last slot of Nₖ with Wₖ. This application term is never a literal identity since it must take a head step. Section 2's substitution lemma therefore transports a covered finite trial without any extra check on its annotation. Wᵢ is related by Later to the corresponding unfolded expression with its real tail inserted, by induction on the number of unfoldings. Apply this inside C and transport coverage back. For the second assertion, U(i,k) has a Book under every renaming when all Gᵢ do, by closedness, and is a variable or application. Thus the same substitution lemma gives Book Nₖ. Use the fixed-context equivalence. [Truncation.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Truncation.lean) · [Programs.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Programs.lean)

### Controls and failed constructions

**A real marked lambda.** With B = ★ → ★ take L = B → B, body out(u) as above, Z = B and D = B. The probe has type Πv:B. B → B. The marked lambda applied to I(B) has an R typing at ★. Its open body has a Hit, so it cannot use the quiet rule. The added binder both reports B and allows a matching Q038 selection. The supplied identity is active. The supply fails the Blocked test since B is covered. See [`markerControl`](../formal/FrontierResearch/BlockedCalls/LossChain/Normal.lean).

**A recursive function.** We tried to let the recursive argument compute a function before a product becomes available. Specialize C018 with result A instead of ★ and step G instead of F.

    bit = ★ → ★ → ★
    yes = λa:★. λb:★. a
    no  = λa:★. λb:★. (λc:★. b) ★
    A   = bit → ★ → ★
    G   = λw:A. λb:bit. λx:★. b (w no x) x
    Δ x = E x → A
    h₀  = λx:U. λy:σ x Δ. λc:E x. G (c Δ y (S c))
    Wᵢ  = cᵢ Δ hᵢ (S cᵢ).

Use [C018](../research/claims/C018.md) for U, σ, E, S, cᵢ and the update of hᵢ. As before Wᵢ ⇝⁺ G Wᵢ₊₁. The seed has an R typing at A. Ordinary generation gives the typing of the next argument at A. No Wᵢ contains a literal identity. Even the choice no returns its argument through an extra contraction to ensure this. For typed identity-free terms a Book follows by structural induction. For the extra fields, an identity-free ready term with a Book is covered, since any failure would supply a literal identity on its head path by section 2. Identity-freedom persists on that path. Apply this argument to the annotation and then to its exposed codomain. [Function.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Function.lean) · [`freeRecord`](../formal/FrontierResearch/BlockedCalls/LossChain/Programs.lean)

For the actual argument use the supplier and receiver of section 5.

    Y(w) = Πr:★. (λt:A. ★) w
    C[w] = w yes (M(Y(w))).

M is the function of the annotation from section 5. A single unfolding ends at z no (M(Y(G z))), with z the new variable. It cannot reach a product. Two unfoldings reach M(Y(G (G z))). In both the two-step trial and the real program, the first product retains the copy in Y. The product has a Book. In the trial the copy is identity-free and the wrapped binder requests its literal product Y. The extra field at the binder h:B cannot descend into B's codomain ★. Hence the open trial covers the real program by `Tower.one`.

[Example.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Example.lean) checks the precise boundary. The closed program has an R typing. It has an **active Mismatch**, with exactly one possible Need child Y(W₀). The two calls of the recursive function and the two boolean branches supply no ready literal identity. Then M supplies I(Y(W₀)) and reaches its product. Y(W₀) is itself a covered product, so there is no outgoing Loss or Blocked edge. The displayed wrapper actually selects B. Other choices can inspect the copy of W₀ in Y. They are direct selections in identity-free syntax, hence also Project steps there, and remain so under further head paths. All full Q038 selections from this example are accessible. These are unbounded negative controls. The older [discarding loop](../formal/FrontierResearch/BlockedCalls/Control.lean) has no active supply, so `active` still excludes every Loss step there.

**Limits and next question.** Semantically, replacing the recursive tail by an opaque variable can break typing. For example, the evident try of giving the fixed receiver an identity at a fresh X:★ already fails. Generation requires X ≡ B. A variable and the displayed product have no common reduct. The theorem on finite unfoldings imposes the actual open typing and makes no inference when it is missing. No general typed sequence, accessibility proof, or conclusion on historical postponement follows. Next, in a typed recursive program where all the finite trials have coverage whenever ready, can the use of the concrete tail in conversion invalidate the open typing at every sufficiently large depth? A positive example would isolate where the finite trial argument needs a different abstraction.

### Follow-up to the finite trial question

The unrestricted question just posed permits a fixed second copy of a program. Test that boundary by asking the receiver to keep the concrete type while only its identity argument uses the variable slot. Try an operator returning its input through a nonidentity expression. Each finite trial should reduce to the fresh tail at the type comparison. Check the actual head path, coverage and ordinary typing independently.

**Yes, every trial can fail ordinary typing.** [Frozen.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Frozen.lean) specializes the first-order C018 program of section 5 at

    echo = λx:★. (λy:★. x) ★
    Vᵢ   = program i [echo/f]
    S(X) = ★ → X
    R(X) = λu:S(X) → S(X). (λt:S(X) → X. B) (λh:S(X). (u h) ★)
    C[w] = R(V₀) I(S(w)).

Here B = ★ → ★ as before. The notation R(X) in the display denotes the receiver. Only w varies. In particular, the occurrences of V₀ on the left stay fixed. Each Vᵢ has a Book, is closed, and unfolds in at least one head step to echo Vᵢ₊₁. This follows from the C018 computation, generation and the absence of literal identities. The initial term C[V₀] has an R typing at ★. Type the version with one common variable first, then instantiate it by V₀.

Every C[w] takes two head steps to B, whose Book is immediate. The first supplies I(S(w)) to an active open receiver. The second discards a lambda whose body is an application, so that argument cannot be a literal identity. For the real program the only possible child S(V₀) has a Book by identity-freedom and is a literal product, hence covered. This rules out both Loss and Blocked. No Q038 choice is possible in B.

For the k-th cut, w reduces to the free z by two contractions per echo. Any D typing would force S(V₀) ≡ S(w) by generation at the receiver and product compatibility. Taking codomains and undoing weakening gives V₀ ≡ z. By confluence V₀ would reduce to the free variable z. Subject reduction from its closed typing would type that variable in the empty context. This proves absence of a D typing at **every** depth in **every** context and at **every** type in this system. It uses only the single varying slot of C. Replacing both copies together is a different test.

### Can the finite test ignore the discarded part?

After the frozen test, try to type just the first product of a covered trial. Better, try separate typings at the first lambdas reached by structural descent through its non-lambda syntax. Allow the trial to have no typing at any type. Keep the real program typed. Use substitution only at those lambdas. Recover typing on the instantiated side by reduction from the real program. Check the new condition on the frozen example.

To distinguish the lambda test from requiring a typed first product, also retain C[w] itself as the domain of a product. Check every depth. In this variant the two lambdas must pass separately even though their application is ill-typed.

**Yes.** Assume now Γ D M : T. Call the finite trial usable if it reaches a product with a Book and satisfies the following test on that product. Descend through both children of applications and products. Stop at variables and sorts. At each first lambda reached, including its annotation and body, require *some* ordinary typing for that lambda. The context, result type and even the rule table on the given sort set can differ at each lambda. A typing of the whole product implies this test by generation. There is no requirement to type the finite trial itself or to assign the fresh slot the type of Wₖ.

One usable trial suffices for coverage of M. In fact, close the slot by Wₖ exactly as before. At every depth the images are variables or the same closed Wₖ. At each first lambda, use just its own typing in the substitution lemma. There are no identity images since Wₖ takes a head step. Elsewhere transport the Book structurally. This gives coverage of Nₖ[Wₖ/z] by mapping the trial head path. Every Later pair is related by compatible reduction, by induction and the head prefix in the extra case. Thus ordinary subject reduction from **M** types Nₖ[Wₖ/z]. This supplies the exposed-side typing required by Later.covered. [Surface.lean](../formal/FrontierResearch/BlockedCalls/LossChain/Surface.lean)

In particular the frozen example passes the new test for **every** k, even zero, since B contains no lambda. This separates the stronger theorem from one requiring a typing of the whole trial. Conversely, for any typed failure M as above, **every covered trial**, at any depth, has a first lambda that admits no such typing. Every sufficiently deep trial reaches a product. This is `Tower.barrier`. It does not say all these products have Books.

There is a stronger control in `surviving`. Take Πr:C[w]. ★ instead. Its k-th trial is itself a product, with the ill-typed application still present. Any typing of this product would type the application. Yet each first lambda passes separately. R(V₀) is closed and typed by generation. I(S(w)) is typed under z:★ since all finite iterates of echo at z have type ★. For the Book, the receiver is identity-free. The argument is an identity with no requests and a recorded annotation, built from ★ and that same finite iterate. The instantiated product has an ordinary closed typing. The new test therefore succeeds even with an untypable first product and nonempty lambda checks.

**Remaining gap.** Neither an infinite Loss sequence nor a proof of its impossibility is known here. The trial theorem assumes a presentation by the indicated closed programs. It does not give such a presentation or a usable trial for an arbitrary typed failure. The next question for this method is whether a typed failure in this class forces some ready finite trial to lack coverage even without any typing conditions on that trial. The obstruction is that an untyped lambda can request a product only after the concrete tail is put back.

### Follow-up reproduction

The [scoped checker](../experiments/blocked-calls/loss/replay.py) reuses the previous checker in a separate module instance. Source and checker revision `2e636a5782344b4e782b49830be9c830b689a69f` follows the handoff at `0c5d6471c5d5c8712a6d865b91f289658600fb97`. Main at continuation was `0a65950090c1bc82af386dcdef580ebc0370f063`. The earlier work and original base remain as recorded above.

From a clean checkout run

    export LEAN_NUM_THREADS=1
    python3.12 -B experiments/blocked-calls/loss/replay.py
    python3.12 scripts/reproduce.py --output /tmp/tlca23-loss-infrastructure

Choose a fresh external output directory. The first command after export checks all 95 public theorems in the 19 new modules and replays `FrontierResearch.BlockedCalls.LossChain.Surface` with its imports. The [receipt](../results/blocked-calls/loss/replay.json) pins the source files, exact normalized statement digest and axiom counts. Separate checks on the returned text rejected a removed name, a dropped negation, an injected `sorryAx` in place of `Quot.sound`, and an omitted audit line. No seed or search bound is used. The finite certificate checks above only support the positive typings by soundness. No negative claim uses a fuel cutoff. The second command checks repository infrastructure independently. The shared import list, registry and audits remain with the lead.
