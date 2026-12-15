# When an identity changes its assignment

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7748189061) · [Problem](../research/problem.md)

## Route before investigation

For an ordinarily sorted input to the [two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), try to force a finite mismatch. A new wrapped call needs an identity supplied at a type whose first return is already callable. Trace the actual identity from its introduction to that assignment. Can the change always be charged to a finite part of the original proof, or can an application with a dependent result renew it? Separate inherited comparisons from comparison at the actual substituted domains. Check [C040](../research/claims/C040.md), [C046](../research/claims/C046.md), [the delayed terms](2026-12-15-delayed-codomain-comparisons.md), [literal fields](2026-12-15-literal-fields-at-a-finite-cut.md) and the [paired binders](2026-12-14-head-test-limit.md). Keep [C089](../research/claims/C089.md) and [C092](../research/claims/C092.md) as tests for the unrestricted historical question. Pivot within eight unsuccessful attempts.

## First test. Follow one operand to the binder that uses it

Work in ★ with ★:★. Collapse the sorts of an arbitrary specification to this one if necessary. Ordinary typing, head steps and the literal shapes below are preserved. Use ordinary typing throughout unless R is indicated. All words and positions in an open expression refer to that expression **before** giving its free variables their later values.

For an assignment T and a word w over d,c write Rdy(T,w) if it is possible to expose products by reduction, going to the domain at d or to the codomain under the fresh binder at c, and **exposing a product also at the end**. In particular Rdy(T,ε) is readiness. The choices of reductions do not matter, by confluence and product injectivity. One can use the first weak-head product at each step. Readiness at any word is invariant under conversion, preserved by substitution, and preserved and reflected by injective renaming. These follow by product projection and substitution, using a left inverse to reflect renaming.

Choose an ordinary type at each original node of W, in its original scope. All choices there agree up to conversion by uniqueness in ★. At an application r s take r:Πx:A.B, s:A and r s:B[s/x]. Say this application **gains a product** at w if

    ¬ Rdy(B,w)        but        Rdy(B[s/x],w).

Here B uses a fresh x. This definition does not depend on the choice of representative for r's product assignment. In particular replacing x by a variable cannot cause such a gain. Readiness reflects even a noninjective renaming by pulling back head steps, which inspect no variable equality.

Evaluate an arbitrary head run on W. One may stop at a product, retain the surrounding binders as fresh names and restart in a selected subterm with an empty argument list. Repeat any finite number of times, without reducing under a constructor before making a selection. Use call by name, without evaluating arguments before substitution. Label each occurrence by its original place. More precisely keep each piece of code together with the list of earlier substitutions it still needs. At an application push the argument with its current list and enter the function. At a lambda with a pending argument pop it and continue in the body, assigning that argument to the binder. Call this pop an event. At a variable assigned by an event jump to the saved operand, with **its own** list, retaining the pending arguments. No jump is allowed at an unsupplied name. Descent to a subterm at an inspection can go through substitutions. Follow variable references in that descent and leave the intervening retained binders fresh. Expansion of the saved terms is capture avoiding. Expanding this computation gives exactly the raw head steps and selections, since a pop expands to beta and pushing and following a variable leave the expanded state unchanged. Only finitely many references can intervene, since each points to code saved before that parameter was supplied.

An event compares two open types, in general in different scopes.

* O is the original assignment at the operand occurrence that was pushed, even if this was a variable.
* L is the original domain at the lambda that consumes it.

In the actual run these two types with their respective environments are convertible. This follows from ordinary generation at the redex, ordinary substitution and uniqueness. To justify ordinary substitution throughout, induct over events. Each push keeps an ordinarily typed operand by the current substitution. At a pop the expanded application on the current spine is well typed, as are its parts by generation. Convert its operand to the instantiated domain, which is sorted by generation at the lambda. This extends the ordinary map. At a retained binder use the fresh variable at its instantiated declaration. One can keep all previous retained names by weakening, also after a jump.

**Trace lemma.** Suppose an event has ¬Rdy(O,w) and Rdy(L,w). Then a written application somewhere in W gains a product at

    c^i₁ d c^i₂ d … c^iₖ d w,          k positive and even,  iⱼ ≥ 0.

In the reverse discrepancy Rdy(O,w) and ¬Rdy(L,w) the same statement holds with k odd. The application supplying this gain is visited on the history leading to the event.

### Proof

Start immediately after pushing the operand for the event and follow the evaluation of its operator up to the consuming lambda. On the type of the operator test d w. Its answer is that at O,w by application generation. At the end the answer is that at L,w. At any intermediate point use cʲ d w with j the number of operands still pending **above the chosen operand**.

1. On entering the function r of an application r s prepend c, increasing j by one. Presence on the new side implies presence on the old side by substitution from B to B[s/x]. Hence absence cannot become presence. A change from presence to absence is precisely a gain in r s at the word **before** prepending c.
2. At a lambda pop above the chosen operand remove the first c. The two answers are equal by generation at that lambda, using the original type of its body under the fresh parameter. No substitution is made when testing the open type.
3. At a variable jump an answer may change. The old answer is the binder's and the new one the operand's for the **earlier** event assigning this variable. Use that event with the current word and the opposite discrepancy. The assigning pop must be earlier than the final pop being analyzed, even when it concerns a parameter introduced since pushing the chosen operand.

In the first orientation the first change must be a jump. In the second it may already be a gain. Recursing through a jump strictly decreases the chronological index of the event and prepends one block cʲ d. Ending at a gain prepends one last such block. This proves both assertions, including parity. Interleaving activations of dependent types is allowed. Requiring that every push preserve the answer in both directions would miss the final step of the argument.

## Second test. A restriction on the original applications

Write P for success at every finite address in the head test. A first product must have literal codomain

    Πk:Z.k (λh:X.h a)          or          Πk:Z.k (λh:X.(I(Y) h) a)

with I(Y) = λz:Y.z. Continue at X, and also Y when present. Keep their actual scopes including any dependence on k or h. Use [synchronized necessity](2026-12-15-use-both-annotations.md#third-test-find-the-two-failures-at-one-actual-call). In a successful ordinarily sorted input there is an infinite run with infinitely many wrapped displays in which **both** lambda annotations were unready at their original positions. Briefly, prefer a child with a ready original annotation whenever available. Store a finite record of the syntax and, at each such lambda, the exposed product of its annotation with its own record. These records are finite by structural construction and transport through head steps by substitution as in [C040](../research/claims/C040.md). Choosing an originally ready child gives a strict descent from the current product record to the already stored next product record. Hence the run needs infinitely many other choices. Direct calls and an identity already in the original wrapper have ready annotations by generation, so the remaining case is the one claimed.

At such an observation the old receiving body was (u h) a₀, with u assigned by an earlier event. A literal identity cannot be created by substituting under its binder, since no incoming image is its fresh variable. The two application nodes around h must already have been present. An original literal identity in that position would force both original annotations ready. Thus u points through a possibly empty list of variable aliases to an operand I(Y₀). Its original annotation Y₀ was unready. Its actual annotation is Y up to weakening.

The original assignment of I(Y₀) fails readiness at c. In contrast the declaration of u passes at c. Indeed by generation at u h it exposes a first product, and the application of u h forces that product's codomain to expose a product on substituting the **variable** h. Pull this exposure back through renaming. This is the [open receiver calculation](blocked-calls.md#when-an-open-codomain-is-ready). Read the alias chain from the identity toward u. Where the argument is a variable its assignment agrees with its declaration up to conversion and weakening. Hence somewhere there is an event changing from absence at the operand to presence at the binder.

By test one, a necessary condition on the **original syntax** is an application gaining a product at

    c^i₁ d c^i₂ d … c^i₂ₙ d c,         n ≥ 1.                       (A)

The letters run from the root to the required product. There are at least two domain choices, their count is even and exactly one codomain choice follows the last domain. This is a condition on the application **result assignment**, with the endpoint product itself also required. If every application avoids such gains there is finite escape. The statement is a sufficient exclusion and does not give a decision procedure in the presence of divergence.

### The application must actually inspect its operand

Consider the shortest prefix of (A), possibly empty, at which B lacks the required product. After the preceding projections its head calculation must stop at x with some list of arguments. Otherwise a different variable head or divergence persists, and a product would already have succeeded. The earlier projections commute with substitution at x since their first products were already exposed. Hence **every reduct of B contains x**. Indeed the selected variable spine persists after those product choices and confluence prevents deletion of x. Equivalently, deleting x in a reduct would make that reduct common to B and B[s/x], contradicting the gain. For an empty list s must itself reach a product. For a nonempty list it must reach a lambda. These observations hold in the **original open application**, before supplying any ambient argument. In particular at a normal operand one needs a literal product or lambda. The [predicate telescope exclusion](2026-12-15-arguments-in-the-head-test.md#fourth-test-an-arbitrary-telescope-before-the-final-predicate) also applies. The required call of s cannot start at such a type.

## Third test. Recover the annotation at the chosen word

There is additional information beyond (A). Project in the **open** type B[s/x] along (A), leaving the c binders fresh. Take the endpoint product G. There is an ordinary substitution for the ambient names and the earlier c binders after which

    G ≡ Y

up to weakening, for the actual Y from test two. The **last c binder can remain free**. Both branches at the wrapped display have P, so one cannot dismiss the assignment recovered from the identity as an irrelevant alternative. This statement applies separately to every synchronized observation in the run. Positions in W may repeat, without a uniform bound on the words.

Here is the accounting. Enlarge the observation scope by any needed retained variables, weakening every earlier closure into it. Read a second version of a word in which at c one supplies a specified actual instead of keeping a variable. This version uses the actual assignment at the node. It is insensitive to conversion by product injectivity, confluence and ordinary substitution. For a generically available word, this is the corresponding substitution into the endpoint of the open projection, up to conversion. Prove this by induction on the word. At d take the projected domain. At c use the supplied value at the substituted domain, by conversion, and compose the substitution. A final fresh variable can simply be kept under the last binder.

At every link along the alias chain, the operand and its receiving declaration in the actual run are convertible to Y → Y, by generation at the identity and comparison at each event. Thus at the starting c leave its parameter fresh. Its return is convertible to Y under weakening. Trace the same discrepancy as before, carrying this endpoint.

* Passing to an operator prepends d, preserving the endpoint because its domain agrees with the assigned operand type.
* Pushing an argument prepends c **with that argument's actual closure**. This gives the very same return by application typing. At a pop above the chosen operand this c is removed with the same actual. Product generation at the lambda identifies the resulting specialized return with the assigned body type in its extended environment.
* At a variable jump retain the entire decorated word. The two actual assignments are convertible. When restarting at the earlier event the decorations can include terms supplied later. This is why all comparisons are in the enlarged scope. They are ordinary arguments at the corresponding domains by conversion and weakening. Only the new leading c's represent stack entries in the restarted segment. Its added d separates them from all older decorations.

At the gain stop **before** entering the function of r s. The open word succeeds here, so the substitution calculation gives the asserted instance of G. Testing just the product path with every binder fresh need not give the indicated conversion.

Thus one can also discard gains whose endpoint cannot have any suitably specialized instance convertible to a P term. For example a product with a literal sort as its codomain cannot qualify. The product reached by a P term has a product codomain and these heads cannot join. More generally the [two product paths](2026-12-15-first-bad-subterm.md#first-test-what-the-assigned-types-must-contain) must be possible from the instance, including all their finite concatenations, up to conversion. In particular a closed endpoint with a normal reduct is impossible. These are additional constraints at a product which had to be exposed **without** the final environment.

## Fourth test. Every word in (A) can be necessary for one observation

Take e = ★ and L = e → e. Fix a word (A). Number its d's from the **right**, 1 through 2n. For each j let mⱼ be the number of consecutive c's immediately before that d. Write T ↝ⱼ U here for mⱼ independent arrows over e followed by T → U. In an application to such a function insert mⱼ copies of e immediately before the indicated argument. In a corresponding abstraction insert mⱼ lambdas on unused parameters of type e. Define

    A₀(X) = X → X                   B₀(X) = X → L
    Aⱼ(X) = Aⱼ₋₁(X) ↝ⱼ e             Bⱼ(X) = Bⱼ₋₁(X) ↝ⱼ e    (j ≥ 1).

Thus Aⱼ(L) = Bⱼ(L) literally at every j. Construct values fⱼ(X) at even j and gⱼ(X) at odd j with the corresponding types Aⱼ(X), Bⱼ(X) under X:e.

    f₀(X) = I(X)
    g₁(X) = λu:B₀(X). Πr:e. Πk:((X → e) → e). k (λh:X.(u h) e)
    fⱼ(X) = λv:Aⱼ₋₁(X). v fⱼ₋₂(X)
    gⱼ(X) = λv:Bⱼ₋₁(X). v gⱼ₋₂(X) .

In these formulas the inserted parameters apply at g₁'s u and in the last two lines at v according to j. The inserted arguments of v use j−1. All typings use the common rules, since u h:L and hence (u h) e:e. Run

    ((λX:e.f₂ₙ(X)) L) ((λX:e.g₂ₙ₋₁(X)) L)

with the m₂ₙ arguments before the right operand. The right side as written is an **application**, so when passed as a variable the head computation still has to enter it. The levels on the two sides are consumed in alternation. The result at the head is the displayed product with u replaced by I(L) and X by L. In the source both X annotations are unready. Thus a joint event occurs although the test then stops at L.

Only the two applications to L can gain a product. All other applications use returns independent of the argument. At the left application the only new products are the two L occurrences in A₀(L). Their addresses are (A) and the word with its final c replaced by d. At the right application the only new product is the first L in B₀(L), whose address ends in d. This proves exactness for a single observation. It gives neither an unbounded lower bound for the words used in one infinite computation nor any infinite display.

## Fifth test. Can one discard the predicate that displays the wrapper?

In the [fixed function calculation](2026-12-15-a-certificate-for-the-shifted-arguments.md#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice), put X = f w. In the open template X reaches a variable head w with pending operands. The equality parameter is

    p : Eq(e → B,X)          Eq(A,T) = ΠH:(e → e). H A → H T .

To produce the wrapper the function uses p C Q I(X) with C = λT:e.(X → T) → e. The application p C by itself gains a product at d d c. Before applying, follow d to H (e → B) and stop at H. Afterwards the domain is convertible to (X → e → B) → e. Its d c endpoint is e → B. Hence test two alone might just detect this use of dependent elimination in the display code.

Instead take the [fresh probes](2026-12-15-a-certificate-for-the-shifted-arguments.md#eighth-test-a-check-on-the-operand-alone) with no occurrence of that continuation supplied. Use the specific projection codes of that test. In their successive open observations put r₀ = r, rᵢ₊₁ = wᵢ. For each i one must have

    rᵢ Lᵢ gᵢ ⇝ gᵢ wᵢ Bᵢ pᵢ                 pᵢ H t ⇝ t .

The gᵢ are fresh, not the concrete continuations. Here Lᵢ:e and

    gᵢ : Πw:Fᵢ₊₁.ΠB:e.Eq(e → B,fᵢ₊₁ w) → Lᵢ .

Use the corresponding actual occurrences of the projections in this formula, up to the comparisons of that construction. What matters below is that the return to test at the equality binder is unready with w fresh, and agrees with fᵢ₊₁ w at the actual input. Indeed the designated function projection reaches a lambda applying its input to e and the next continuation. The fresh H:e → e and t:H (e → Bᵢ) are used only at the chosen probe. They do not occur in its delivered triple. In particular the two possible arguments of H agree up to conversion in the actual scope, by typing the path to t. Earlier pairs Lⱼ,gⱼ stay open.

### A second kind of gain

Use a word over d,c again, but end by asking for a neutral head

    v A          with **exactly one** operand A and with A ready.

Specify the name v. It can be a free name of the original occurrence or one of the c binders traversed in the word. Keep the latter binders fresh as before. This question is invariant under conversion. Expose products up to conversion, then require conversion to v A with A convertible to a product. Confluence and variable-head projection show this is equivalent to the head test and give uniqueness of A up to conversion. No use is made of the value of v.

Say r s gains this answer at w for v if it holds on B[s/x] but fails on B for that same name, where the application has been typed as in test one and x is fresh. Thus x is **not** the name sought. In the case of a name bound along the path use the same c position on both sides. Discard variable operands s for now.

**Claim.** For each stage i of a successful closed ordinary operand r there is such a gain at a written application of **r itself**, with an odd number of d letters. With the actual substitutions for its free variables and the indicated instantiations at c, the final operand A is convertible to e → Bᵢ. The selected v becomes the fresh H, literally.

### Keep track of the name

In a finite run to this probe, flag the free variables of each piece of code whose actual images in that environment are **literally H**, not just convertible. Flag a c binder if the argument decorating that c in the actual projection calculation of test three is literally H. Test for a neutral endpoint v A with v any flagged variable and A ready. This extends test one with one change of terminal question.

In the trace the answer still reverses roles at a jump, and the two answers at a pop above the chosen argument still agree. The flags of a closure are taken from its **own** environment both at the jump and at the earlier push. At the pop the flag on the removed c becomes just the flag on the binder variable in the body. At a push the generic question on B has a flag on x exactly when s becomes literally H in its current environment.

* If s is a variable, the answers agree in both directions. The two flags match, including when the variable already appears in B. Pull head evaluation back through the possibly identifying renaming. A variable at the head is flagged before the renaming exactly when its image is flagged, and product readiness of the operand reflects.
* Otherwise x is unflagged, since raw substitution cannot turn a nonvariable into H. Presence in B persists in B[s/x] as the flagged head stays a variable. If the answer changes, choose the actual flagged head v in B[s/x]. This gives a gain for that specific name even when several variables were flagged. At the first point where B could not continue in the same way, its open computation must have encountered x. This time a gain can also come from replacing a head x by a computation returning v A. It need not first expose a product.

At the terminal gain the product choices and the endpoint of the neutral head can again be transported by test three. Its head v specializes to H itself, so projection of H from a conversion H T ≡ H T′ gives T ≡ T′. In particular if the actual projected expression is H (e → Bᵢ) up to conversion, then the selected open A gives e → Bᵢ after the indicated substitution.

## Sixth test. Two traces of the same returned variable

First describe how to represent the probe history without attributing the result to applications of auxiliary code. In addition to the original nodes of r use the following operations.

* Start with a variable standing for r at F₀ and jump to the original r at that very type. This root change preserves all answers by conversion. At later stages take the earlier delivered w as a bound input at the next F. In either case append the fresh variables Lᵢ,gᵢ as two applications to that variable. Both applications have variable arguments.
* When a head computation returns gᵢ with three pending operands, regard gᵢ as a receiver of these three inputs at its declared telescope. Record the three pops only to fix environments. In expanded syntax gᵢ remains the fresh variable. Do not replace it in any other saved term or assignment. For these bookkeeping pops the tests on the receiver and the subsequent binder types agree by projection of its written declaration, just as at an ordinary lambda. In particular the last binder has the written open type Eq(e → B,fᵢ₊₁ w). If gᵢ was reached through any chain of aliases, finish the jumps to the fresh variable before performing the three pops.
* To continue to a later stage use the variable for the first delivered operand with the frozen environment of that pop. To perform the test at the chosen stage use the variable for the equality proof at the third pop. Append H,t as fresh variables to this last variable. The declaration of t is needed at the **actual** input only. In the open scope one can give it H (e → B), since only the operator's typed projection to the t port is needed before taking the jumps. Equivalently follow the two probes below directly on the assignment of p with a pending H and t, without forming an open application to t. No assumption that H (e → B) converts to H (fᵢ₊₁ w) in this open scope is allowed.

All declaration changes on these added variables are either by the earlier actual assignment comparison or the receiving telescope just given. All new calls have variable arguments, so none can supply a gain. In particular a jump at a later stage to the first delivered operand uses the earlier event for w. Merely treating wᵢ Lᵢ₊₁ as an original application, with the uninstantiated written type of wᵢ, would be unjustified. One only needs the actual ordinary typing of the closures and the generic typing of the separate pieces used by this trace.

Now run from the equality variable p with H,t pending, stopping **immediately before** the final lookup of the fresh t. Its binding event is the pop that consumed the second pending operand. All other lookups are jumps to earlier actual events as before. In particular H cannot be inspected at the head on this path, and no previous t lookup can occur, since either would terminate the computation.

Start with two questions on the open Eq type.

1. At **c d** the answer is yes. The first c is flagged by H, and the selected domain is the predicate on e → B. Trace until the lambda taking t. The corresponding question there is at its parameter type.
2. At **c c** the answer is no. The selected return is the predicate on fᵢ₊₁ w with w still a variable. Trace past that lambda to the final lookup of t. The corresponding question there is at the variable's written type.

Both actual endpoints are convertible to H (e → Bᵢ). In the first trace the second letter d is protected by the pending t. In the second the two c's account for H,t and are removed as those arguments are consumed. Use test one's stack operations throughout. An alias of t must be followed until reaching the actual parameter that used the fresh argument, so the two final questions have **identical** answers by variable generation, weakening and the identical flags on the common variables.

If the first changed, follow its first reversal from yes to no. A gain right there has one d. If the reversal is a jump, the earlier event has absence at its operand and presence at its declaration, adding an even positive number of d's by test one. If the second changed from no to yes, the first reversal has to be a jump. The earlier event has presence at the operand and absence at the binder, adding an odd number to zero. Thus in both cases we get an odd number, as claimed. The arguments decorating the word still give the two actual endpoints by the proof of test three. At a jump in the second trace with no remaining letter, use the empty word as the starting suffix. This proves the claim.

## Seventh test. A check on the polarity and the location

As a control for just one probe, replace Fᵢ₊₁ by e and fᵢ₊₁ w by w. Put D = e → e. Use

    K(L) = Πw:e.ΠB:e.Eq(e → B,w) → L
    refl = λH:(e → e).λt:H D.t
    r = λL:e.λg:K(L). g D e refl .

These ordinary typings follow directly since Eq(e → e,D) is Eq(D,D). The two fresh tests succeed by two head steps each. In r the gain occurs at g D. Its word is c d c c. Enter the scope of B, take the equality domain and enter H and t. The endpoint was H w with w unready and becomes H D. The name sought is the first c binder **after** d. There is no product gain of test two there. In fact the product path itself ends at the variable head H in both cases. The remaining application to e does not expose a new product at the predicate operand e → B, which is already a product. The last application returns L independently. The applications of H, including those inside K, return e independently. In particular the gain needed by tests five and six cannot in general be sought just in the computation of the equality proof, since here that proof is a normal reflexivity.

### Repetition at the actual fixed function

Return to the actual codes. By the [separation of the applications](2026-12-15-reading-a-shift-at-a-head-step.md#seventh-test-actual-applications-cannot-repeat-either) and its [consequence for the Bᵢ](2026-12-15-reading-a-shift-at-a-head-step.md#eighth-test-what-must-already-occur-inside-the-operand), the types e → Bᵢ are pairwise nonconvertible, even allowing separate substitutions for the older names. The fresh probe arguments themselves can be open, as required for that result. The earlier argument uses the particular shift in these projections. It would be unjustified to assume the same for arbitrary solutions of abstract equations about Fᵢ.

There are finitely many written applications in r. Thus **one** of them must have gains at odd words giving infinitely many pairwise nonconvertible instances of the final A. More precisely the following alternative holds at that application.

* The words needed there have unbounded length, hence its original result assignment admits product paths of unbounded length.
* One word and one selected name suffice for infinitely many stages. At that position one fixed open A must admit pairwise nonconvertible instances of the indicated kinds.

For the second case take a common word from a bounded set and a common name from the finite original scope and the binders at that word. The generic endpoint operand is unique up to conversion. The instances use the actual decorations and environments of different probes. The two possibilities need not exclude one another when allowing other choices of gains. This proves no assertion that a particular application must be **executed** infinitely often. An old event can supply arguments used in arbitrarily many retraced histories. Mere finiteness of positions is insufficient.

In the bounded case there is even a fixed free name of A which occurs in **every reduct** of A and receives infinitely many different images up to conversion, after collapsing all names in the target to e. These last substitutions are raw. The separation theorem still distinguishes the resulting endpoint instances. If every name that remains in every reduct had only finitely many possible images, take a single reduct of A omitting all the other names. This exists by joining the finitely many reductions that individually omit them, since absent variables cannot return. The resulting expression could then have only finitely many instances up to conversion by congruence, impossible. In particular the distinguished name sent to H cannot be the only persistent name. By successive thinning one may even keep an infinite subsequence on which each of the finitely many images is either constant up to conversion or pairwise distinct.

Thus the operand cannot have, for every such application, both bounded generic product paths and a finite set of possible endpoint instances up to conversion. In particular under the path bounds one cannot get by with endpoints all convertible to closed terms. Nor can a particular gain work even once if all the relevant instances have normal reducts. Indeed the actual type fᵢ₊₁ wᵢ is convertible to the next application supporting repeated probes, whose unbounded product paths preclude a normal reduct. No restriction here assumes a bound on the ambient local telescope.

## Eighth test. Must there be arbitrarily late gains?

There is a positive result if the **open calculation used for the question** may change with the cut.

First use any ordinary W with P. Restart at a visited child in its present scope, with all substitutions made up to the restart. Apply tests one through three to that finite term, finding a later display, and an application visited in that intervening run with gain (A) in the restarted syntax. Continue from a child of the later display. This constructs a single path by concatenating finite choices. Every segment uses at least one new pop, since it needs the fresh supply. Each gaining application is pushed above a tracked argument on the way to a lambda, so it too is consumed in the segment. The displayed application in the calculation on the cut term can equally be followed in the original run. Unfolding variable references only inserts lookups, leaving the pushes and pops unchanged.

At each cut every application node in the new starting syntax is an instance of an original node r s by an ordinary substitution ρ into the current scope, possibly extended under intervening binders. Indeed the selected annotation is an uncomputed piece of the exposed product, with the preceding arguments supplied. Any internal application is either an old node with these substitutions or inside a supplied value, where the same assertion holds by induction on earlier events. The selected terms use no reduction in their fields before the cut. Thus the open types for a repeated gain can always be taken as

    Bρ under x:Aρ              and              (B[s/x])ρ ,

with ρ lifted under x in the first expression. By finiteness there is one original application consumed infinitely often, with gains at arbitrarily late cuts in this sense. **Every reduct of its original B retains x.** Otherwise the same erasure would be available after every ρ and make the two answers agree. This holds also when the operand was originally just a variable that has since received an image.

There is a similar timing conclusion for the fixed operand r of tests five through seven. Start again at each wᵢ in its actual fresh scope. Its further tests still succeed with the next projected codes. It is a finite term from the original operand by the same argument about unevaluated arguments. The synthetic probes supply only fresh variables. By the odd-word result a genuine application of this syntax is needed after the restart. Choose one such push for each i in the fresh histories, running the first probes along the sequence and branching for the equality probe at the chosen endpoint. There are genuine applications arbitrarily late, including the possibility of applications used only on the equality branches. For a fixed original position chosen infinitely often the original B again retains x in every reduct. Here erasure before supplying the argument would give identical answers for every name other than x, in particular the selected name in test five.

Neither conclusion forces a gain at the **uninstantiated** written types for those late events. For example let F:e → e, r:Πx:e.F x and consider r e. With F open both the generic and returned types have a variable head. After setting F to λz:e.z by a substitution, r e still has no gain since e is a sort. Using r L with L = e → e instead, the very same substitution gives a gain at the empty word. For (A) take F to be λz:e.((z → z) → e) → e. The specialized application to L gains at d d c. Use a fresh r at the specialized declaration in both examples. This is an ordinary substitution in each case. It does not establish that every unbounded run needs new gains only visible in this way.

### Keeping the gains at actual events

For each selected gain one can make **all** the actual substitutions at the event, including the decorations along c, still leaving out the single substitution for x in the negative calculation. This is a comparison of raw expressions. The later arguments need not type check against the domains on the negative side.

For products, follow the successful open projections in B up to the first missing product. The head steps to those products commute with arbitrary ambient substitutions and with substitutions for the c parameters as they become available. At the first failure the head was x, as proved in test two. With x kept fresh that same calculation still stops at x. On the positive side the products in B[s/x] persist to the end in exactly the same way. In fact this works with any further values, provided x stays fresh.

For a neutral gain keep v a variable, as it is in the actual instances with v sent to H. If the first failure is earlier than the terminal question, use the same argument. Otherwise the negative side either reaches x at the terminal head, or already reaches v A′ and the calculation on A′ stops at x. There is no third case. A different variable other than x, a different arity at v or divergence would persist on substituting s for x. In both possible cases x still blocks the answer when all the other values have been given. The positive side still reaches the specified variable on one ready argument. The raw expressions for the two calculations at their common prefix can use the very same actual c arguments. Lift them past x without giving them any new free occurrences of x.

Thus at arbitrarily late selected applications, with all the other values as in the run, replacing just that argument by a new variable still makes a difference at the selected path. This does not recover a gain with all the **other** parameters left open.

## Kernel check of the trace calculation

The following input checks the central implication in test one. T and U are open assignment labels, taken up to agreement on all Rdy questions. A Segment with index n has n pending arguments above the selected operand. A jump carries the **earlier** segment from that operand's operator to its receiving lambda as a strict subtree. Thus constructing the tree from the run uses the chronological induction in test one. The constructor adjust allows weakening, conversion and more generally agreement on these questions. The table lists pairs B,s from application typing. Test with value true asks for a positive even number of d's added before its suffix. Compare propagates the answer forward at even parity and backward at odd parity.

At local base `81f5a5ad3c6152ea7af9132437fa4b866a3a5119`, Lean 4.33.1 accepted this via `lake env lean --stdin` in `formal/` with one thread. The axiom report lists propext, Classical.choice and Quot.sound. The construction of a segment from a program, endpoint substitutions and tests two through eight are ordinary proofs.

```lean
import FrontierResearch.Uniqueness
namespace FrontierResearch.Ports
open Tm Regular
universe u
variable {S : Type u} {T U A B m : Tm S}
inductive Dir where
  | d | c
open Dir
abbrev Word := List Dir
variable {w : Word} {p : Bool} {n : Nat}

def Rdy (T : Tm S) : Word → Prop
  | [] => ∃ A B, Conv T (pi A B)
  | d :: w => ∃ A B, Conv T (pi A B) ∧ Rdy A w
  | c :: w => ∃ A B, Conv T (pi A B) ∧ Rdy B w

theorem move (x : Conv T U) (h : Rdy T w) : Rdy U w := by
  cases w with
  | nil =>
    obtain ⟨_,_,k⟩ := h
    exact ⟨_,_,x.symm.trans k⟩
  | cons a w =>
    cases a <;> obtain ⟨_,_,k,y⟩ := h <;> exact ⟨_,_,x.symm.trans k,y⟩

theorem domain : Rdy (pi A B) (d :: w) ↔ Rdy A w := by
  constructor
  · rintro ⟨_,_,x,h⟩
    exact move (Uniqueness.piParts x).1.symm h
  · exact fun h => ⟨_,_,.red .refl,h⟩

theorem codomain : Rdy (pi A B) (c :: w) ↔ Rdy B w := by
  constructor
  · rintro ⟨_,_,x,h⟩
    exact move (Uniqueness.piParts x).2.symm h
  · exact fun h => ⟨_,_,.red .refl,h⟩

theorem substRdy (h : Rdy T w) (σ : Nat → Tm S) : Rdy (T.sub σ) w := by
  induction w generalizing T σ with
  | nil =>
    obtain ⟨A,B,k⟩ := h
    exact ⟨_,_,convSub k σ⟩
  | cons a w i =>
    cases a with
    | d =>
      obtain ⟨_,_,k,y⟩ := h
      exact ⟨_,_,convSub k σ,i y _⟩
    | c =>
      obtain ⟨_,_,k,y⟩ := h
      exact ⟨_,_,convSub k σ,i y _⟩

def pad : Nat → Word → Word
  | 0, w => w
  | n+1, w => c :: pad n w

inductive Test (tail : Word) : Bool → Word → Prop where
  | first : Test tail false (d :: tail)
  | keep {p w : _} : Test tail p w → Test tail p (c :: w)
  | flip {p w : _} : Test tail p w → Test tail (!p) (d :: w)

theorem Test.padBy {z} (h : Test z p w) (j : Nat) : Test z p (pad j w) := by
  induction j with
  | zero => exact h
  | succ _ i => exact .keep i

abbrev Table (S : Type u) := Tm S → Tm S → Prop
inductive Segment (t : Table S) : Nat → Tm S → Tm S → Prop where
  | done {T : _} : Segment t 0 T T
  | adjust {n T V U : _} : (∀ w, Rdy T w ↔ Rdy V w) → Segment t n V U → Segment t n T U
  | push {n A B s U : _} : t B s → Segment t (n+1) (pi A B) U → Segment t n (B.inst s) U
  | pop {n A B U : _} : Segment t n B U → Segment t (n+1) (pi A B) U
  | jump {n X Y O L U : _} : Segment t 0 (pi O X) (pi L Y) → Segment t n O U → Segment t n L U

def Imp (p : Bool) (a b : Prop) := if p then a → b else b → a

theorem Imp.compose {a b d : Prop} (x : Imp p a b) (y : Imp p b d) : Imp p a d := by
  cases p <;> simp only [Imp, Bool.false_eq_true, ↓reduceIte] at * <;> exact fun h => by solve | exact y (x h) | exact x (y h)

variable {z : Word} {t : Table S}
def Safe (t : Table S) (z : Word) :=
  ∀ {B s w}, t B s → Test z true w → Rdy (B.inst s) w → Rdy B w

theorem compare (safe : Safe t z) (h : Segment t n T U) (k : Test z p w) :
    Imp p (Rdy T (pad n w)) (Rdy U w) := by
  induction h generalizing w p with
  | done => cases p <;> exact id
  | adjust eq _ i =>
    rw [eq]
    exact i k
  | @push n A B s U mem _ i =>
    have r := i k
    rw [pad, codomain] at r
    refine Imp.compose ?_ r
    cases p with
    | false => exact fun g => substRdy g (single s)
    | true => exact safe mem (k.padBy n)
  | pop _ i =>
    rw [pad, codomain]
    exact i k
  | @jump n X Y O L U _ _ i j =>
    have r := i (Test.flip (k.padBy n))
    rw [pad, domain, domain] at r
    refine Imp.compose ?_ (j k)
    cases p <;> exact r

theorem necessary {X Y : Tm S} (h : Segment t 0 (pi T X) (pi U Y))
    (no : ¬ Rdy T z) (yes : Rdy U z) :
    ∃ B s w, t B s ∧ Test z true w ∧ Rdy (B.inst s) w ∧ ¬ Rdy B w := by
  apply Classical.byContradiction
  intro bad
  have safe : Safe t z := fun {_ _ _} b p d => Classical.byContradiction
    fun k => bad ⟨_,_,_,b,p,d,k⟩
  have r := compare safe h (Test.first (tail := z))
  rw [pad, domain, domain] at r
  exact no (r yes)

#print axioms necessary
end FrontierResearch.Ports
```

## Result and remaining question

A successful ordinary input to the head test needs an even positive number of domain choices in a specific gain at an original application. An endpoint must specialize to the identity annotation. In the fixed function test there is a separate requirement inside the argument alone with odd parity and infinitely many nonconvertible endpoint instances. The first control realizes every proposed word (A) in a single observation. The second shows how a proof with no computation of its own can already force a neutral gain elsewhere. Independent review checked the parity calculation, the reconstruction of the endpoint, the extra operations for the fresh probes, the padding in test four and the timing argument including the raw substitutions. Only the displayed abstract trace implication was checked in Lean.

Historical EP remains **open**. Success in the two-branch test would give a counterexample. Exclusion by this method would leave the [paired-binder countertest](2026-12-14-head-test-limit.md) and [dependent application](2026-12-15-reducing-the-argument-of-a-marked-call.md) to deal with. The [printed replacement](../research/claims/C001.md) is already refuted separately. Can a single finite proof keep producing the required assignments when every chosen application must still depend on its actual argument after all other substitutions?
