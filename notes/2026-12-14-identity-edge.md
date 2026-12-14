# Three arguments at polymorphic identity

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Two entries](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/01007ac904ffa10f83f4c12fe48c0efd3bd37e9a) · [Promotion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3122640e0bfa956685463da4d641d1f2246423e1) · [Equivalence](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/23914967bc89171b001cfe56db136dd221188703) · [Checks and review](../reviews/identity-edge.md)

Consider the ordinary polymorphic identity and two fixed types.

    H = ΠX:e.X → X
    I = λX:e.λx:X.x
    K = H → e

For any k:K we have I K k I ↠ k I. The first I serves as a function and the second I as an argument. Both occurrences refer to the same closed term at the same type in the same context.

**Historical expansion postponement (EP) fails exactly when the original [C033 graph](../research/claims/C033.md) has a self-edge at (Γ,I,H) for some Γ**, in each system with e:e and rules (s,e,e) and (e,s,e) for every s. In fact three arguments suffice to witness failure of the identity test. Fewer always pass. The context is existential. The theorem does not require it to be empty. There is no known failing example here.

[The Lean statements](../supplements/identity-edge/EdgeFinal.lean) apply in each such system, in particular ★. In Ω⁺ they characterize the universal question at any universe, by the two directions of the repository's [closed specialization result](../formal/FrontierResearch/ClosedReturn.lean).

## The exact test

Use the original [rules](../research/problem.md) and the definitions in [Spines](../formal/FrontierResearch/Spines.lean), [Alternating](../formal/FrontierResearch/Alternating.lean) and [Pivotal](../formal/FrontierResearch/Pivotal.lean).

* A term m **handles** T if after every reduction m ↠ n there are n ↠ w and T ↠ C with Γ ⊢R w:C. For a literal sort the response has that very sort. Handling passes to every reduct and back from any one reduct by confluence. The latter statement needs handling at the reduct. A single typing there is insufficient.
* F(M) contains ordinary typings with ordinarily sorted assignments passing every list of arguments from M. A test first applies any variable map preserving D and R into an R-valid context. It then applies any finite list, choosing ordinarily sorted products up to conversion. The result must handle every permitted ending type. The empty list is included.
* The lower class L is the least fixed point of F composed with itself. The upper class U is F(L). We have L = F(U) and L ⊆ U. An edge x → y means x passes in F(M) but fails in F(M plus y) for some L ⊆ M ⊆ U with y in U. An entry includes its context, term and assignment.

In R-valid Γ take any upper entry k:K. In the next display every added entry belongs to Γ. The verdict concerns I:H and allows **every** future and ending type.

| Argument pool | Verdict for I:H |
| --- | --- |
| L | Pass |
| L plus I | Pass |
| L plus k | Pass |
| L plus k and I | Pass exactly when k I handles e in Γ |

[Proof of the table](../supplements/identity-edge/EdgeExact.lean). The empty list passes by normality. With just X, reduce I X to λx:X.x. Invert any reduction of this abstraction. The upper entry X handles e by its empty test and conversion. Use its returned domain for the variable, product and abstraction. With X and y, reduce I X y to y. Product injectivity up to conversion and substitution make the remaining list legal at y's recorded assignment. This works even if the chosen products contain redexes.

If y is lower it accepts the entire remaining upper list. If it is I:H we can [repeat with two fewer entries](../supplements/identity-edge/EdgeSolo.lean), no matter how many copies occur. If it is k:K there is [at most one more argument](../supplements/identity-edge/EdgePass.lean). This must have type convertible to H. K is not convertible to H since their domains are H and e. Thus k cannot be its own input. A lower input succeeds by upper membership of k. The only other case is I itself in Γ. There the assumed response to k I suffices. Conversely K:e is lower, so the enlarged pool admits [K,k,I]. This list forces handling of k I.

Consequently a failed k I gives I → I with one additional entry k before adding I. With zero extras the second row always passes. There are also edges I → k and k → I. [No list of length at most two](../supplements/identity-edge/EdgeLength.lean) can fail at I, even from all of U. With two inputs the second entry already handles its type, and no suffix remains. The bounds concern tests **at I**.

## Why this covers every failure

First take an arbitrary specification, without any of the mixed rules. Call an assignment A good here when after every permitted variable map and every reduction of the image, some further reduct has some R sort in the target. Different responses may have different sorts. Consider the following implication.

> Every upper m:A with good A is lower.

[This implication is equivalent to EP](../supplements/identity-edge/EdgeCriterion.lean). One direction follows from U ⊆ L under EP. For the other use [enriched ordinary typing](../formal/FrontierResearch/NormalTelescopeEnriched.lean), where application includes a formation derivation for its domain. Map variables to lower entries at the exact ordinary substituted declarations in an R-valid target. Induct on the enriched derivation to show that the image of the subject passes all lower lists in the target.

* The [maps](../supplements/identity-edge/EdgeEnv.lean) compose with every permitted renaming. Thus the induction conclusion also yields safety after such maps. Variables use L ⊆ U. Weakening drops one image. Sorts have no argument. Conversion changes the starting type.
* At a product recover a reduced domain by its induction. Use the fresh variable there at the original substituted domain by conversion. Variables are lower by neutrality. Recover the codomain in this extension.
* At a lambda with a nonempty list, put the first lower input in the map and use the body induction. With the empty list recover the domain as for a product. After the body induction has chosen an assignment reduct, apply the codomain induction to **that reduction**. This gives an R-sorted further assignment, and hence an introduction with matching premises.
* At an [application](../supplements/identity-edge/EdgeFundamental.lean) the argument induction, ordinary typing and domain formation give upper membership of the argument. The separate domain induction says the assignment is good. The displayed implication now admits the argument to the function's lower test. This is the sole use of the implication.

Apply the result to the identity variable map on an R-valid context. The exact substituted instances in [C013](../formal/FrontierResearch/Functions.lean) handle their assignments by the empty test, giving EP. This argument does not assume the general preservation of R under reduction.

## Forcing promotion with one identity

Now assume the mixed rules and that every upper k:K in an R-valid context handles k I at e. We prove the displayed implication. The observer and expansion ideas come from [the A135 discussion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122#issuecomment-7710745188). The proof here builds directly on the earlier public revision [d99912d5](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d99912d5b150ffbeb2b9a09e82594479561e55af). It uses goodness of the **argument domain** in the final induction.

**First eliminate at e.** For upper f:A→e and d:A with good A put

    k = λi:H.i (A→e) f d .

The type A→e is itself an upper argument of type e. In any future, recover the domain at whatever sort is available and use the rule with right input e. A lower i accepts the three upper entries A→e, f, d. For the empty test at the [new lambda](../supplements/identity-edge/EdgeBind.lean) ask this same question with the fresh variable as i and rebuild the abstraction. No assumption about the availability of a lower closed inhabitant is needed. Thus [k is upper](../supplements/identity-edge/EdgeBridge.lean). Its call at I reduces to f d, which therefore handles e.

**Test any list.** Take an upper m:A with good A in any future and any upper argument list xs. Retain the ordinary, sorted assignment W before the final conversion. This [same choice](../supplements/identity-edge/EdgeList.lean) works if the head is changed to any variable at A. To test the result, introduce a fresh variable z:W′→e with W′ ↠ W and W′ R-sorted. We explain existence below. Now

    f = λg:A.z (g xs)

is [upper at A→e](../supplements/identity-edge/EdgeObserve.lean). A lower g accepts xs in every future, and the neutral z accepts its response. For the empty list at f, recover a reduced annotation and take a fresh lower variable there as before. The preceding elimination gives handling at e of z (m xs). For each requested reduct of m xs reduce the argument under z. Every returned term still has that head. Inverting the application and variable yields an assignment below the weakened W′. [Remove z](../supplements/identity-edge/EdgeLower.lean) by strengthening on the reduced argument and join the resulting assignment with W. Conversion to the actual ending type finishes the test. This holds for every future and list, so m:A is lower.

**Why the observer is available.** For any D typing in an R-valid context, [expand both subject and type](../supplements/identity-edge/EdgeExpand.lean) to an R typing with a sorted or literal assignment. Under a binder use a new R-sorted declaration reducing to the old one. When converting a term h from R-sorted U to convertible R-sorted X, use

    (λj:e→X.j e) (λd:e.h) .

Reduce the assigned domains to a common reduct before applying. This term has exact type X and reduces to h. A literal U convertible to a sorted X has an axiom by ordinary subject reduction on X. At application, expand the written product and cast the expanded children to that product and its domain. Exact substitution sorts the resulting assignment. For W:s, reduce the assignment of its expansion to s. This lemma changes the subject. It supplies W′ without assuming EP.

## Exact lambda and limit

If EP fails, take the failed upper k. Its edge to I forces a lambda reduct by [C037](../formal/FrontierResearch/GapTerm.lean). Ask the empty test twice as in [binder matching](../formal/FrontierResearch/Functions.lean). The second annotation reduces from H, so it is H by normality. The returned codomain reduces to e. We therefore get [an actual separator](../supplements/identity-edge/EdgeIntro.lean).

    Γ,i:H ⊢R b:e
    b[j/i] handles e for every lower j:H after every permitted renaming
    b[I/i] fails to handle e in Γ .

The new k = λi:H.b remains upper by reduction. Conversely such a b gives an upper k by the same abstraction argument. The application k I **and its immediate contractum** have exact R sort e. Failure would concern a later request. A mismatch at the original annotation alone cannot settle the question.

The remaining problem is to construct such a body or prove that its responses at lower inputs force a response at I. Upper membership of I is already proved. Assuming it lower in every valid context would assume an equivalent form of EP.
