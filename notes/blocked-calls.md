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
