# Which supplies can reach a later probe?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7748921955) · [Problem](../research/problem.md)

## Route before investigation

At an application of the [fixed function](2026-12-15-a-certificate-for-the-shifted-arguments.md#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice), leave one argument open until the fresh continuation returns. Test whether any future probe can still consult that argument. Compare the [open application test](2026-12-15-delivery-of-identities.md#third-test-leave-just-one-parameter-open) in the whole two-branch problem, the [assignment changes](2026-12-15-when-an-identity-changes-its-assignment.md), the [construction with only the first probes](2026-12-15-finding-the-operand.md#second-test-keep-passing-the-first-probe), [C089](../research/claims/C089.md) and the [paired-binder limit](2026-12-14-head-test-limit.md). Seek a finite escape or a necessary persistent failure in the underlying dependent application. Pivot within eight unsuccessful tests.

## First test. Leave every older variable in scope

Use ordinary typing in ★ with e the sort. The fixed projections in the cited construction give the following types and calculations. At each stage use the actual next projection in the corresponding field. The operator reaches a lambda with written domain of the form

    F = ΠL:e.J(L) → L
    J(L) = Πw:D.ΠB:e.Eq(e → B,f w) → L
    Eq(V,Y) = ΠH:(e → e).H V → H Y .

Here D is the next type and f a designated next function projection. These are closed. The body of the lambda at r is r e G with the indicated continuation, a literal lambda on w,B,p passing C,Q and an identity to p. We will use two facts from the actual calculations.

* Replaying the head computation at fresh L,g and then at fresh H,t with their actual arguments produces the specified product. This requires both paths

        r L g ⇝ g w B p             p H t ⇝ t

  with L:e, g:J(L), H:e → e, t:H (e → B). All choices of fresh names avoid earlier names. Here ⇝ means weak-head evaluation. No argument is evaluated in advance.
* At the fresh heads themselves ordinary typing gives w:D and f w ≡ e → B by subject reduction, generation at g and t and projection at H. Thus this **next** designated application is ordinarily sorted and reaches a product, with L,g still fresh. It need not be the same expression as the application in the product after the actual arguments.

**Observation.** The two probes and their indefinite repetition follow from ordinary sorting and readiness of the current designated application in **any** ordinary ambient context. Readiness means reaching a product. The older variables can even have arbitrary dependent types capable of returning the fresh L or H T after taking enough arguments.

Expose the actual function lambda by head steps. By generation at the application, r has its written domain F. In the fresh test r L g has type L. A divergent head would persist after supplying e,G. No lambda, product or sort has this type, and L cannot have it or take arguments. If an **older** variable reaches the head, the actual e,G still leave it there with its stack, contradicting readiness. This forces g with exactly three arguments by its declaration.

Likewise p H t has type H (f w). The remaining computation to a product at the actual values uses this expression with the indicated substitutions, including e,G, then C,Q, and with the identity waiting. Divergence or a head older than L,g persists, including after adding the trailing argument. A lambda, product or sort cannot have this predicate type. Neither L nor g can give it even after applications, by their written types. H itself can give only a product or e. Thus t is forced, with no arguments. These exclusions concern the **fresh** probe before substitution. The second fact now gives the inductive step. In particular there is no need to assume that every inhabitant of type L in the larger context returns g.

Repeat the first probes in order, using the delivered w as r at the next stage. Keep every older L,g. Test p on a separate branch at each stage, so the new H,t are not used to make the next call. Call a stage this computation to g, with its optional separate equality branch. The observation requires the actual designated codes, not just a list of types of the displayed shape.

## Second test. Stop replacing a parameter after one stage

Consider a head contraction in a first probe on the way to g. Write its **actual** state as

    (λx:A.b) a d₁ … dₙ .

All previous substitutions are made. Work in the current ambient context, including L,g. The open test asks whether

    b d₁ … dₙ

has **any** ordinary typing with x:A added as a fresh variable. The d's are weakened unchanged. In particular the test passes if n = 0.

Track this one supply to x, distinguishing a reference to it from any coincidentally identical term. At a contraction one can keep a parameter with an environment storing the given argument, and follow a reference only when needed at the head. At an application push its argument with its own environment. At a lambda pop one and enter the body. Keep earlier environments unchanged when looking up an argument. This is the [labelled evaluation](2026-12-15-when-an-identity-changes-its-assignment.md#first-test-follow-one-operand-to-the-binder-that-uses-it). To track just one supply, keep x as a fresh name and perform all other substitutions literally. At x in head position insert a in just that position. These two descriptions agree on every visit to the chosen supply. Expanding environments except at that event realizes the second calculation. It takes the same beta steps and the same lookups there, omitting lookups at other events.

**Claim.** If the open test passes, there is **no** head lookup of this supply in any later stage, including on any of its equality branches. Both probes at the current stage can still make such lookups.

After the chosen contraction proceed in the open expression, using the head replacements just described. Substituting a for x always gives the actual state. No two successive replacements are needed as a has no free x. Each replacement preserves the ordinary assignment by [generation and replay](2026-12-15-delivery-of-identities.md#first-test-force-only-the-current-head). In particular a has type A before this insertion. All other head steps preserve the assignment by ordinary subject reduction. Continue up to the head g with its three arguments, making a final replacement if necessary. The open result is

    g w′ B′ p′ ,

with the three actual values obtained by substituting a. Its ordinary typing forces p′ : Eq(e → B′,f w′) at the original continuation declaration, unchanged by the addition of x. Now try p′ H t, giving t type H (e → B′) in this **open** scope. Replay the successful equality probe, still allowing head replacements of x. This must terminate at t. One cannot stop at an open x with t as its instance, since a predates t. Ordinary typing at the original assignment H (f w′) gives

    f w′ ≡ e → B′ .

This suffices for the observation in test one, with x itself now among the older names. Every later stage starting at w′ succeeds with x left completely alone. Substituting a into these head paths leaves every step and the terminal fresh heads intact. No head lookup of x can intervene, since on the open path it would stop at x. This proves the claim.

More generally start at **any** ordinarily typed open expression with the same fresh g, and expand a finite ordered list of definitions x:A := a. Require each a to have type A in the preceding context, with definitions forgotten. Suppose the expansion reaches g and passes the two probes at this stage. Here g and its type are fixed, older than the definitions. Replace defined heads by the corresponding unexpanded values. Consecutive replacements go to strictly earlier definitions. The same proof establishes the conclusion simultaneously for all of them. It is important to have those typings before expanding the definitions.

## Third test. A version for every path in the general head test

Start with any ordinarily sorted term satisfying P. This is the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). At the first product require the literal codomain

    Πk:Z.k (λh:X.h a)         or        Πk:Z.k (λh:X.(I(Y) h) a)
    I(Y) = λz:Y.z .

Continue at X in the first case, at both X and Y in the second, at every finite address. Take a single infinite path through this successful tree, with arbitrary choices. Each stage computes to its product and selects one annotation. At selection enter just the code on the way to the chosen annotation, leaving the intervening binders fresh in their actual scopes. Inspection of a piece outside this path for the literal display test is not counted as a lookup. There is no reduction in the product during inspection.

**Claim.** At a head contraction during a stage use exactly the open test of test two. If it passes, this supply cannot be used at the head during any later stage. Descent to a selected annotation through the supply itself can happen at most once on the entire path.

First replay to the current product with head replacements of x as before. Take the open product obtained, which has an ordinary typing, and whose instance is the actual first product. Consider any such open product on the path. If its display is already correct, the selected open annotation is ready by generation at a direct call or by generation and ordinary contraction at the wrapper. Follow the open computation to its first product. Substitution gives the actual head path exactly. A head lookup of x is impossible.

Otherwise the [three possible repairs](2026-12-15-literal-fields-at-a-finite-cut.md#first-test-what-repairs-a-mismatch) give a complete list. If x supplies the whole codomain on k or the lambda on h, the selection enters its image. If x supplies I(Y) and Y is selected, it does so as well. From then on there is no reference to **this** supply in the new code. Indeed the image predates that event, is weakened under any intervening binders and starts with an empty stack. No operand outside the selection is retained to bring that event back.

One case remains. The open term has the call (x h) a and the choice is X. Use the fact that the actual value of x, a literal I(Y), was typed at A **before** adding x. Its domain Y is ready by typing at the actual wrapper, equivalently by success on its other branch. In the open term the declaration A of x converts to Y → Y, and by generation at x h the type X converts to Y after weakening. Thus X is ready already, by confluence and head standardization, removing the weakening by renaming. Its first product is obtained without ever looking up x. This proves the induction for any path. Collapsing sorts to ★ for the assignment comparisons preserves the actual syntax and all these head steps.

There is a useful strengthening for the path choosing Y at every wrapper. Allow several names to be left open and use arbitrary images, as long as the current open product has an ordinary typing and the actual product is its instance. Until entering one of the images, the chosen path never looks up **any** such name at a later head. Indeed in every repair case the choice enters the repairing image. At every correct open display ordinary generation gives readiness of the selected open annotation. No typing of the individual images is needed in this strengthening. It does not assert that the current open product can be reached with arbitrary images while retaining its typing.

## Fourth test. One individual supply must serve unboundedly many stages

For the fixed function take just the sequence of first probes, always proceeding at the delivered w. Equality probes matter for the proof but are absent from this sequence of operations. For P take **any one** infinite path as in test three. A supply means an individual lambda pop with its argument, distinguished even from repetitions at the same syntax position. Include in the history every push, every pop and every jump at a variable, retaining aliases. Use the original finite syntax throughout, with environments, as in test two.

**Claim.** After every stage there is a new supply which will be looked up at the head in infinitely many distinct later stages. Thus there are infinitely many such supplies, even for one pair of original positions for the pushing application and consuming lambda. Each of these supplies fails the open test in its own actual scope.

Start for the moment at the beginning. A finite syntax position is visited when entering its code. There must be infinitely many visits in the original syntax. For P each stage needs a product. For the probes only the two fresh arguments are added from outside in a stage. They cannot supply the operator of a successful later first probe, both because they are bare variables and because the new head g is fresh. In particular there must be a lambda for consuming the fresh inputs at every stage.

Choose a position of smallest depth visited infinitely often. The initial root is entered just once apart from visits accounted for below. Entries from enclosing syntax include the function of an application, a lambda body, and descent through a product to a selected annotation. In the first probes also count the first delivered operand selected from the stack as entered from the application that pushed it. The push giving this selected operand is used at most once for that selection. It cannot be a push of the added fresh inputs. They are consumed before the terminal head g, since g itself was the second input. Even if a selection follows a reference, the jump into the target of that reference counts separately. Every such entry from enclosing syntax can happen only finitely often at the chosen position. There are only finitely many strict ancestors, each visited finitely often, and each visit provides finitely many downward moves.

So there must be infinitely many jumps to this position. It is the operand of a written application whose visits are finite by the depth choice. Only finitely many pushes, hence only finitely many pops, could store the chosen argument position. Some **one** pop must therefore be used infinitely often. For P, after entering that image on a selection the very same pop is inaccessible for the rest of the path, by the earlier-environment argument of test three, which does not need the open typing. In the first probes we start head evaluation at the selected operand itself. Thus in either calculation the pop is used infinitely often at the head. Each finite stage makes only finitely many jumps, since consecutive jumps refer to strictly earlier saved values.

Now restart at the next chosen expression after any specified finite number of stages, with all earlier substitutions made. This gives another finite input, in general open and larger. The same argument gives an infinitely used pop **after** the restart. It is one of the original run's pops with the same repeated uses. Indeed expanding all variables assigned before the restart commutes with every later push, pop and descent, deleting just the old reference jumps. An earlier closure cannot refer to any of the later pops. In particular a lookup of a later parameter is retained at that very parameter even if its value leads to old references. This proves the timing assertion. Since all newly added probe arguments are fresh variables fixed thereafter, none of their own pops can supply an infinitely used value. Taking a repeated pair of written positions is now legitimate. Tests two and three force the open failure for each such individual pop.

### Two immediate constraints on these same supplies

In the actual state (λx:A.b) a d₁ … dₙ the following hold.

* The operand a reaches a lambda. In the probes the old value alone cannot produce a future fresh g at the head. In P a computation with no arguments at a lookup would lose this pop forever, since a predates it. At an infinitely repeated lookup with pending arguments the only possible head form of a is a lambda. A variable head at an older name cannot give a product or the fresh g, and a product or sort cannot consume arguments.
* There is at least one pending d, and x occurs in **every reduct** of the type of the open body b. By the [precise domain conflict](2026-12-15-delivery-of-identities.md#the-precise-domain-conflict), trace the first pending argument which cannot be supplied with x open. The preceding assignment either gets stuck on x or has a domain depending on x in every reduct. If the initial assignment of b had a reduct avoiding x, then, on supplying a, the same reduct would still be available. Project the products from this reduct along the actual arguments. All domains can be chosen x-free, all pending d's weaken unchanged, and all the applications would already type in the open context by conversion. This contradicts the open failure.

These are properties at the actual pop, **before** using its argument. They allow every length of intervening local telescope.

## Fifth test. How much survives at one time?

Choose k different pops from test four at that same pair of positions. Look at any boundary after the last of them, starting the next stage at the selected closure. Follow references from a closure to the earlier closures stored for its **free** variables only. Record the pop on each such edge. Then **all k** chosen pops must still be reachable. A pop unreachable from the current closure cannot be used later. New terms can only use the present references, fresh inputs, or arguments saved after this boundary. This follows instruction by instruction, using the free variables of both children at a push and of the body except for its own parameter at a lambda.

Let b ≥ 1 bound the number of free variables of any original piece of code. At depth h the reference tree has at most b + b² + … + bʰ edges up to and including that depth. Thus the required reference depth tends to infinity, even asking only to retain this one pair of positions. At a later jump to the **oldest** of these k pops, its stored operand predates the whole list. All k must then remain reachable from the pending stack together, because all k must still be used in the future. The stack may have unbounded length.

### Which growth might come only from aliases?

This proof counts a variable supplied for a variable, including a chain reaching the same operand each time. For instance in the untyped term (λx.x x) (λx.x x), retaining all the jumps makes every new supply refer back to the preceding one. Its head computation makes infinitely many lookups of **each** event. After the first event every new one can be removed by following aliases directly. That example has no successful displays.

In the fresh probes there is a separate reason that the actual operands rᵢ at the boundaries must grow, **after all aliases are removed**. Their assignments, up to conversion, are the successive closed projections along c d d, choosing codomain then domain twice. They are [pairwise nonconvertible](2026-12-15-reading-a-shift-at-a-head-step.md#fifth-test-what-a-complete-development-leaves). The head terms rᵢ need not themselves be closed, so apply this argument after giving all the earlier L,g pairs ordinary closed values, keeping the original ambient context Γ fixed. Such values exist by taking e for L and a constant three-argument function returning e for g. Ordinary uniqueness then separates the resulting rᵢ. The sizes of those instances over Γ must tend to infinity, since there are only finitely many expressions of bounded size up to bound names over that fixed finite scope.

There is a qualification to this size argument. The closing terms for the g variables have annotations at varying closed types. To force growth already in the open rᵢ use instead the [separation of the second operands](2026-12-15-reading-a-shift-at-a-head-step.md#eighth-test-what-must-already-occur-inside-the-operand). That argument for a closed starting operand extends to the present Γ by [separation of actual applications](2026-12-15-reading-a-shift-at-a-head-step.md#seventh-test-actual-applications-cannot-repeat-either). Indeed e → Bᵢ ≡ fᵢ₊₁ wᵢ by test one, and the raw repeated probes of wᵢ persist under every substitution for the older names, including those of Γ. The application separation uses exactly this hypothesis in the common target scope. The raw first probes commute with any substitutions for the earlier names. If two rᵢ coincide after replacing **all** their older names by the single sort e, the fresh paths to g coincide, so the second operands also coincide after that replacement of the earlier names. Keep the newest pair the same on both sides and then collapse it too. This contradicts separation, which allows independent raw substitutions for all these names. Therefore even the sizes of the rᵢ with the old names replaced by e tend to infinity. This replacement does not change syntax size.

In fact the rᵢ cannot even **convert** after separate arbitrary substitutions for their older names. Apply the same argument at a common reduct. A head computation to a variable with a fixed number of operands projects across compatible reduction to the same head with reducts of those operands, by head factorization. Thus the second operands after making the substitutions would have a common reduct. Separation again forbids this. In particular the least size of **any** reduct at the successive boundaries tends to infinity. Otherwise collapse the free names to e in those small reducts and obtain a repetition.

In particular in the original finite program, the lengths of reference paths needed to expand the current operand are unbounded even counting just references to **nonvariable** pieces. They tend to infinity when taking the longest path at each boundary. Otherwise along a subsequence the expansion would have bounded size, by the same finite branching argument after compressing unary chains of aliases. This last argument counts even code in annotations or other parts never entered by the first probes. It does not show that infinitely many of the **infinitely used** pops store nonvariable operands.

## Sixth test. What is the type of an argument used this often?

Take the probes and one of the actual arguments a in test four, with its assignment T in the context of the supply. This argument and type stay fixed. Consider all later first probes reaching this supply. At such a lookup the current head computation, after the jump, is

    a q₁ … qₙ ⇝ g w B p .

Here L,g are the new pair, absent from a and T. The application has assignment L by head subject reduction. Each q may depend on L,g and on the older names. In particular the q's need not have independent types.

**One fixed prefix is forced.** Expose the products of T by weak-head computation, leaving every parameter fresh. There is a finite telescope

    u₁:A₁, …, uₘ:Aₘ                       2 ≤ m ≤ n

after which the residual type R stops at some uⱼ with a list of arguments. The length m and index j are fixed independently of the visits. The term a u₁ … uₘ reaches a head uₗ, possibly with operands. In each visit at least one parameter in this fixed telescope has both properties below.

1. Its actual qᵢ fails to have its original type Aᵢ under the fresh telescope. In particular i > 1, and some earlier parameter occurs in every reduct of Aᵢ.
2. With u₁,…,uₘ initially left open, it is encountered at the head in computing a u₁ … uₘ, allowing head replacements of the preceding encountered values that **do** have their original types. The replacements can repeat and use the same actual q's. No trailing q's beyond m are applied in this calculation.

**Proof.** All generic products already visible up to n agree by substitution and injectivity with the corresponding actual assignments at the call. A product after n steps would give a product at L. Thus there is a first unready field R after m ≤ n products. With the first m arguments given, this field must either expose a product for the next argument, or convert to L if m = n. A divergent head or any fixed constructor or older variable other than a product could not do this. A product in the generic field was excluded. Thus its head is some uⱼ, forcing m ≥ 1.

Now a u₁ … uₘ has ordinary type R. Its head evaluation cannot diverge, by substitution of the actuals and appending the remaining arguments to the head path. A lambda, product or sort contradicts the head of R. No older variable could later give the fresh g. This gives the generic uₗ head. Continue, replacing just the head whenever its actual is typable at the original declaration. Use the entire current ambient context, including L,g, with all the u's added fresh. The q's have been taken from the actual state so none contains a u. Each operation preserves the original assignment R and realizes a step or no change on the actual path. There can be at most one replacement between actual steps.

If a head other than a u is reached, it still cannot be a constructor or a lambda. A variable other than g would block the successful actual computation. But g, even partially applied, has only an assignment with a product head or the assignment L, neither convertible to a type headed by uⱼ. This uses the actual fixed g declaration and works even if some external arguments are still waiting. Hence there is a stop at an unreplaceable uᵢ. Its Aᵢ cannot reduce to a term omitting all preceding parameters. Otherwise the same reduct after filling in the earlier q's would already identify the assignments, which suffices by ordinary conversion at the sorted declaration. Even one fixed earlier name must occur in every reduct, by confluence applied to finitely many possible omissions. This proves the two properties and forces m ≥ 2. This is a use of [the argument for a dependent list of replacements](2026-12-15-equality-at-a-head-display.md#fifth-test-allow-genuinely-dependent-later-declarations), with a fixed old operator and the **new** g rather than a test just of a single equality.

In particular a sequence of calls at arbitrarily long stacks does not suffice if every argument used infinitely often can expose at most one product generically in its type. Nor does it suffice if successive domains of that telescope can all discard the earlier parameters. There is no requirement on the normalization of its fields.

## Seventh test. Preserve the individual uses under all open reductions

For the general test now choose **X throughout**, even at a wrapper. In the fixed function calculation continue to take just the first probes, without running the separate equality branches. Choose one infinitely used supply from test four. At any subsequent position expand all references in the current expression and stack **except** references through that particular supply. There write a fresh variable x. Its unmarked value a was saved before the supply, so contains no reference to it. Expansion at x by a gives the actual state, up to weakening. In a first probe apply any still pending operands. At the beginning of a new probe include the two added arguments L,g. At a boundary in P take the selected expression itself.

Call the resulting finite expression M, in the actual surrounding context extended by x:A from that supply. This context is legal, with later actual declarations kept as they were. Only positions in **head computations**, including their initial states and terminal heads before selecting, are in question. No hypothetical replacements in the context are made. Consider also the position immediately after the chosen pop with M = b d₁ … dₙ.

**Claim.** No term convertible to M in this open scope has **any ordinary assignment** there. In particular no reduct of M can omit x. This holds at every one of these positions. At a head occurrence it applies both to x q₁ … qₙ and to a q₁ … qₙ with x left in the operands, whenever an infinity of later uses remains.

### Why the lookup trace survives

Keep x open except for replacing a head x by a just there. At such a lookup record the number of pending operands. Every finite part of the continuing computation, up to successive head lookups and selections, projects through **any compatible beta reduction of the open expression**. The projected calculation has the same lookups of x at the same arities and stages. Other beta steps can be lost.

To check this, split each stage at its x lookups. An open head path to x with its stack projects to an open head path to x with a componentwise reduced stack. This is the variable case of [head factorization](2026-12-15-reading-a-shift-at-a-head-step.md#first-test-what-survives-a-change-of-the-expression). Indeed a head contraction projects across a reduction either to zero steps or one head step with the same arity, with the endpoints again related by reduction. At a terminal variable all reducts preserve head and arity. Insert a on both sides of this terminal comparison to get the next open comparison. This allows any finite number of lookups at a stage.

* In a probe the terminal variable g also projects, with the selected first operand reduced. Start the next comparison there with the new arguments appended.
* At a product on the X path the open endpoint is a product. Its instance has the successful display. The entire codomain on k or lambda on h cannot come from x, since entering that image discards all later uses. Hence the literal open syntax has the X position, with a direct body, a wrapped body, or (x h) applied to an operand. This list uses only the raw freshness argument of test three, without assuming an open typing. In every reduct of this product the X position persists with a reduct of X. A literal wrapper may contract, giving the direct body instead. This is why here we follow X. A proof following Y at such a contraction would lose the selected position.

This proves the assertion by induction on the requested finite part. It works equally at a position obtained by making an x replacement but no beta step yet. In particular every open reduct still has infinitely many later stages using that supply.

### Consequence for ordinary conversion

If a reduct N of M had an ordinary typing, use the replacement argument on N. With x fully supplied the new calculation still has the required success. For probes, the projected first computation reaches the same g with reduced actual arguments. The equality probe at the third still returns t by the same variable-head projection. For P the actual continuation is successful by persistence under reduction, and the X continuation survives. Substitution into the open reduction gives in both cases the initial actual reduction needed for this comparison.

Test two or three, starting with N and the one definition x := a, forbids all later head uses. This contradicts the projection of the open calculation. An ordinarily typed term merely convertible to M would give an ordinarily typed reduct by confluence and ordinary subject reduction. This proves the claim. In particular a reduct omitting x would coincide with its instance and have the ordinary typing of an actual reduct.

This argument even allows changing the declaration of x to **any** sorted type at which a is ordinarily typed, keeping the actual older declarations and the probe variables fixed. With a single such image uniqueness in ★ makes this last freedom immaterial. The important quantifier is over arbitrary **expressions convertible to the open state**, with both expansions and reductions allowed.

The failure concerns opening a particular occurrence history. The actual expression after supplying a is ordinarily typed throughout. Thus this is stronger than failure of just the open application test at the pop, and different from absence of a reduction-only sort of an ordinarily sorted term.

## Eighth test. One occurrence suffices

The actual states can be large and can contain many references to the same supply. Among the finitely many free occurrences of x in M of test seven, distinguish them by separate names, each with value a. Compute with head replacements at those names. There must be one occurrence responsible for infinitely many of the future head lookups, since this computation is the same as the one with a single name up to those labels. Head replacement inserts the unlabelled a, and all new references arise by copying. This use of labels is valid also in the display inspection. Test the actual display and follow X, keeping the distinguished origins in the annotation.

Keep that one occurrence open and substitute a everywhere else. The computation with this one name still makes all its indicated lookups. Pre-expanding a different name from the beginning just removes the replacement operations at that name. Test seven therefore applies to the new expression as well, including the assertion about **every convertible expression**. Thus at arbitrarily late applications one can require this obstruction on abstracting just **one copy**, with all other copies supplied. The same conclusion holds for any choice of further copies to leave open along with this one. Use ordinary substitution of a for extra independent names, or the same labelled replay if using a common x for all the retained copies.

### A necessary dependence in the actual typing

Apply this to any state of a first probe. The path to that single occurrence in the actual state goes only through lambda **bodies** and application nodes. Otherwise its copies could never be used on the first-probe computations, which never consult a lambda domain or enter a product. In particular the origin can be followed past any later binder without changing a.

Choose ordinary assignments coherently by generation at the actual state. At the occurrence itself use x, with the same assignment by conversion from A. Try to retain the original assignments up the path. The only possible failure is at an argument position. At such a position write the operator's product assignment as Πz:U.V, the actual argument as q and the argument with the one change as q′. When the old assignment of the changed argument has been retained so far, ordinary application gives a new assignment

    V[q′/z] .

If any reduct of this expression omits x, it is also a reduct of the old result V[q/z], since the operator is unchanged. The old assignment can be restored by ordinary conversion, using its sorting in ★. At a function child the unchanged operand preserves the old result. At a lambda body the unchanged formation and domain suffice for the old introduction. All original conversions at these steps can be reused.

Hence for **every** such generation at least one argument position on this path has the following three properties.

1. The changed argument admits its original assignment.
2. Every reduct of the new return V[q′/z] retains x, even though x was introduced at only one occurrence. This forces retention of z in every reduct of V too.
3. The changed application alone has an ordinary typing. It is a strict subexpression of the state, since the whole open state does not have any typing.

In particular it is insufficient that all uses be dependent merely at the written declaration. A return at the actual argument with one copy withheld has to keep this dependence under **every** compatible reduction. This is a version of the [opening test for minimum products](2026-12-15-opening-a-head-proof.md), here at arbitrarily late positions without assuming minimality. It uses the first probes. In the general head test the path can enter an annotation, so the same restriction to argument positions would need another proof.

### When the hole is a whole operand of a call to the same value

At any later infinitely recurring lookup in a first probe write the head as a and leave the selected occurrence open in the stack. This is possible since the newly inserted head has no reference to the old supply. If the selected occurrence is the **entire** jth operand, the dependence in the preceding calculation must be at that jth application. No other argument on the path contains the occurrence. Thus j < n and the result after the jth application with that argument left as x retains x in every reduct.

If j = 1 there is also a [product cycle](2026-12-15-reading-a-product-cycle.md#first-test-what-counts-as-a-return). The domain of the first product of T converts to T itself, by the ordinary application of a to a and uniqueness. More generally, for j in the generic telescope of test six, if Aⱼ has a reduct independent of the previous parameters then the path c repeated j−1 times followed by d ends at T up to conversion and weakening. By the cited result either case would give a uniform ordinary fixed point in ★. This is a conditional consequence. No nonexistence of that fixed point is assumed. A varying domain reached only by **supplying** earlier arguments does not establish a cycle of generic product fields.

## Two controls

Dropping the equality probe from test two gives a false assertion. Start with the [closed stream passing the first probes](2026-12-15-finding-the-operand.md#second-test-keep-passing-the-first-probe). Let d be its delivered first operand, of type D, specializing away the first pair by the closed choices in test five. Its further first probes all succeed. Use at the initial type

    λL:e.λg:J(L). (λy:D.g y e (p y)) d
    p y = λH:(e → e).λt:H (e → e).O (H (f y)) ,

where O is the divergent ordinary inhabitant of ΠT:e.T from that construction. Every first probe still succeeds. The supply of d has empty trailing list and passes the open test. It **is** used at the next stage, when the new L,g are applied to it. The absent step in the proof is exactly the equation f y ≡ e → e at the open y. The displayed p y diverges on the equality probe.

For a control on the strength of test seven, in ★ take L = e → e, a = L, and x:e, u:L. The expression

    (λz:e.e) ((λy:x.e) u)

is not ordinarily typable since u cannot have type x. Supplying a for x restores the typing. Yet the open expression reduces to e. Thus ordinary failure at just one intervening application does not give the exclusion up to conversion. There is no repeated head use in this control.

## Kernel check of the open projection

Lean 4.33.1, at base `aa04d0ba6cf7014753283980478c9a313c169625`, accepted the following input with one thread in `formal` via `lake env lean --stdin`. The axiom report for retained is propext and Quot.sound.

Replace swaps the head variable of index i for a in a spine of length k, retaining the operands. Walk allows ordinary head steps and records the successive lengths **only** at these replacements. The stop predicate G is any predicate preserved under compatible reduction. Hence one may also use the predicate of being a reduct of a particular open endpoint. This allows projecting to the same variable with reduced operands or to the same product with reduced fields. The formal result concerns one finite segment in one scope. Inspection at a product, changes of scope, extraction of infinitely many uses and the typing consequences above are ordinary proofs.

```lean
import FrontierResearch.WeakHead
namespace FrontierResearch.ReplayUse
open Tm WeakHead
universe u
variable {S : Type u} {s t a b m n : Tm S} {k i : Nat}

inductive Replace (i : Nat) (a : Tm S) : Nat → Tm S → Tm S → Prop
  | here : Replace i a 0 (var i) a
  | more {k : Nat} {s t b : Tm S} : Replace i a k s t →
      Replace i a (k+1) (app s b) (app t b)

theorem Replace.project (h : Replace i a k s t) (r : Red s m) :
    ∃ n, Replace i a k m n ∧ Red t n := by
  induction r generalizing k t with
  | refl => exact ⟨_,h,.refl⟩
  | trans _ _ p q =>
    obtain ⟨_,u,v⟩ := p h
    obtain ⟨_,w,z⟩ := q u
    exact ⟨_,w,v.trans z⟩
  | beta =>
    cases h with
    | more p => cases p
  | app _ v p _ =>
    cases h with
    | more g =>
      obtain ⟨_,u,w⟩ := p g
      exact ⟨_,u.more,.app w v⟩
  | lam | pi => cases h

inductive Walk (i : Nat) (a : Tm S) (G : Tm S → Prop) :
    Tm S → List Nat → Prop
  | stop {m : Tm S} : G m → Walk i a G m []
  | step {m n : Tm S} {w : List Nat} : Step m n → Walk i a G n w → Walk i a G m w
  | look {m n : Tm S} {k : Nat} {w : List Nat} : Replace i a k m n → Walk i a G n w →
      Walk i a G m (k :: w)

theorem retained {G : Tm S → Prop} {w : List Nat}
    (stable : ∀ {s t}, G s → Red s t → G t)
    (h : Walk i a G m w) (r : Red m n) : Walk i a G n w := by
  induction h generalizing n with
  | stop g => exact .stop (stable g r)
  | step b _ ih =>
    rcases WeakHead.project b r with s | ⟨_,s,t⟩
    · exact ih s
    · exact .step s (ih t)
  | look h _ ih =>
    obtain ⟨_,p,q⟩ := h.project r
    exact .look p (ih q)

#print axioms retained
end FrontierResearch.ReplayUse
```

## Evidence and boundary

Independent readings checked tests one through three for arbitrary older names and both choices at a wrapper, the recurrence and restart of test four, simultaneous retention, the fixed prefix, the open projection through reductions and the one-copy argument. The references to the shifted projection proofs use the specific closed codes of those notes.

In summary, success forces **infinitely many supplies each used infinitely often**. On the X path or in the fresh probes a single occurrence of such a value can already be indispensable to ordinary typing up to conversion. In the fresh probes every recurring operand requires a fixed telescope of at least two products with a genuine dependent mismatch before the first blocked result. Unbounded growth of the operands does not by itself force unbounded growth in the types of the repeatedly used closures.

Historical expansion postponement remains **open**. The open variables here test ordinary assignments before supplying a value. The [actual dependent application](2026-12-15-reducing-the-argument-of-a-marked-call.md) still needs compatible reductions at the supplied argument in an arbitrarily long context. Even a complete exclusion of these head witnesses would leave the [paired-binder test](2026-12-14-head-test-limit.md). The [printed direction](../research/claims/C001.md) remains refuted separately.

**Next question.** Can a recurring value be forced to return at a generic product field of its own type, or can the same value keep passing through domains available only after intervening arguments have been supplied?
