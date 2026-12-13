# One preceding argument permits infinitely many visits

13 December 2026 · [Issue 68](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/68) · main base `709d0ebafd00a586b90e6f0bba708c5a404ef2a6`

**The n + 1 bound fails.** With one declaration and ★:★, a single starting type admits infinitely many visits. Each first argument can depend on the bound variable y even up to conversion. The annotation can stay ★ throughout. Every visited type in the displayed sequence has a reduction-only proof at ★.

In the three-sort table of [the first round](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/685fb365ddeea04d30f8dab8139868055673264c/notes/pair-witness.md), fix one declaration once. For every n there is an input with n consecutive visits at the literal r. For every n there is also an infinite chain repeating n visits at r followed by one at e. Whether one input in this table admits infinitely many visits **all at r** remains open.

[Historical expansion postponement](../research/problem.md) remains open. The starting judgments already have R proofs, hence satisfy the historical conclusion with no final expansion. Following a domain is an optional test. Nothing forces a derivation to follow this chain.

## A visit with one declaration

For [Adams’s original question](https://tlca.di.unito.it/opltlca/opltlcasu30.html) we follow the [historical reading](../sources/README.md#which-way-does-the-arrow-go). Use the [repository rules](../formal/FrontierResearch/Rules.lean). D allows ordinary conversion and R only reduction of an assigned type. Start from any D typing in a finite prefix Γ. A visit from m to X chooses any finite compatible β reduction, including zero steps,

    m ↠ Πy:X. (k a) (λd:L.y).

Here k is one variable of Γ or y itself. Both a and L are in Γ,y:X. Continue at X in Γ. In [Visit](../formal/FrontierResearch/ExtraArgument/Visits.lean), k has index 0 for y and index 1 for the newest external declaration. The final 1 is the occurrence of y under d. Neither a nor L is fixed between visits. The counterexamples use only the newest external declaration.

In the table with axiom ★:★ and rule (★,★,★), take

    k : ΠT:★. (★ → T) → ★
    P(X) = Πy:X. (k X) (λd:★.y).

For X:★ the first argument is X itself. The declared second domain becomes ★ → X. The displayed lambda has exactly this type and P(X):★. The loop below supplies finite terms Wᵢ with Wᵢ ↠ P(Wᵢ₊₁) for all i. Thus k repeats, although its declaration does not refer to itself. The argument X brings k back into the next type. No use of y inside a is needed here.

[Rank.bound at 685fb36](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/685fb365ddeea04d30f8dab8139868055673264c/formal/FrontierResearch/PairWitness/Rank.lean) tests k (λd:L.y) without the preceding argument. It remains valid. In fact none of the three one-sort sequences below has even one such shorter visit. Joining the two candidate products would equate a rigid variable applied to two arguments with one applied to a single argument. See [noShort](../formal/FrontierResearch/ExtraArgument/Persistence.lean).

## Dependence and internal reductions

To carry y as well as X, use the following different declaration. Arrows have unused binders.

    D₀ = ΠL:★. ΠT:★. T → ★
    p  = λL:★. λT:★. λz:T. L
    q₀ = λL:★. λT:★. λz:T. T
    k  : Πa:(D₀ → ★). (a p → a q₀) → ★
    a(L,X,y) = λb:D₀. b L X y.

Under y:X, a has type D₀ → ★. Its two projections reduce to L and X. Reduce the domain of the type of k a to L → X to use λd:L.y. The first argument itself cannot be converted to a term from Γ weakened past y. Rename y alone while fixing the older variables. A weakened term is unchanged. Joining the two codes would identify different variables in the last argument of the rigid b. The projections discard y, but reducing a by itself cannot discard y.

Write H = ★ → ★. For each case set Wᵢ = Gᵢ(F) Lᵢ with G from the next section. In F = λg:H.λL:★.… let X abbreviate the indicated expression, without adding a redex.

| Case | L₀ and next label | X | Body of F |
|---|---|---|---|
| Plain | ★, then ★ | g ★ | P(X) above |
| Packed | ★, then ★ | g ★ | Πy:X. (k a(L,X,y)) (λd:L.y) |
| Changing | ★, then L → ★ | g (L → ★) | Πy:X. (λw:★. (k a(L,X,y)) (λd:((λv:★.v) L).y)) ★ |

The head steps of Gᵢ(F) preserve its trailing label argument. In every row X becomes exactly Wᵢ₊₁. In the last row weak-head reduction stops at a product with the unused w redex in its body. No weak-head path reaches the requested external application shape. Contract under y, then contract inside the annotation to get the indicated visit with Lᵢ. The labels are normal and pairwise nonconvertible by product injectivity. An unrestricted visit could also leave the annotation redex in place.

[The Lean proofs](../formal/FrontierResearch/ExtraArgument/Persistence.lean) include `dependentChain`, `hidden`, `different` and `counterexample`. The packed case refutes even well-foundedness with a fixed head and literal ★. There is no need to assume a stage convertible to its successor.

**Other reduction choices.** If m ≡ Wᵢ, join m with the displayed reduced product. Every reduct of that product retains the head k, both applications, the final lambda and its body y. Its label is already normal. Hence m admits a visit to a reduct of Wᵢ₊₁. Moreover *every* product reachable from m has domain convertible to Wᵢ₊₁ by product injectivity. Induction on accessibility now gives a contradiction, even with a fixed ★ in the first two cases. See `persists`, `everyDomain`, `infinite` and `literal`. This argument is about raw conversion. It does not give R subject reduction for arbitrary representatives.

## Why the loop is typed

Use the [C018 construction](../research/claims/C018.md) with H in place of its final ★. Keep U, τ, σ, d, p⁺, S, J, Ω, E and c₀ exactly as defined there. To make the change explicit,

    Δ     = λx:U. E x → H
    h₀    = λx:U. λu:σ x Δ. λc:E x. F (c Δ u (S c))
    cᵢ₊₁  = S cᵢ
    hᵢ₊₁  = λx:U. hᵢ (d x)
    Gᵢ(F) = cᵢ Δ hᵢ (S cᵢ).

All names abbreviate finite syntax, with capture-free shifts. The only free variable in the generic version is F:H → H. The computations cᵢ p h ⇝ h Ω h⁺ and hᵢ x u c ⇝ F (c Δ u (S c)) ignore p and x, respectively. At zero contract the displayed lambdas. Each successor changes just that ignored input before applying the preceding equation. Therefore Gᵢ(F) ⇝ F Gᵢ₊₁(F) by weak-head steps. See [unfoldStream](../formal/FrontierResearch/ExtraArgument/Stream.lean).

The typing argument needs care because the conclusion concerns R at **every** index.

1. The original c₀ still accepts Δ and a proof of J Δ. In h₀, c Δ u has type Δ (d x), reducing to E (d x) → H. The same S c as in C018 supplies the argument since σ (d x) p reduces to σ x (p⁺). F takes the resulting H to H. Thus h₀ fits J Δ after the domain joins. The last S c₀ fits E Ω using σ Ω p ↠ J (p⁺). [Certify.sound](../formal/FrontierResearch/Certify.lean) checks the fixed open seed at H with fuel 30.
2. Keep F a variable. Ordinary subject reduction and application inversion at F Gᵢ₊₁(F) give ordinary typing of each next G at H. The declared domain of F is H.
3. Recover R assignments of c₀, h₀ and Δ by application inversion on the R seed. If λx:A.b has an R assignment and u has exactly the shifted A under x:A, the introduction proof types λx:A.(λx:A.b) u after weakening the inner lambda. Substitute u exactly in the sorted codomain to form the outer product. This gives the two sequences of functions by induction. The fixed arguments p⁺ and d x are separately certified with fuel 25.
4. At each application combine the R assignments of both parts. Ordinary uniqueness in the one-sort table makes the assigned function type convertible to the needed product. Join, then join its exposed domain with the assigned argument type. Both changes are admissible reductions. Finally the assigned type is convertible to H, which is normal. Reduce it to H. [openStage and specialized](../formal/FrontierResearch/ExtraArgument/Stages.lean) now allow exact substitution for F. Each concrete F has an R certificate at H → H and each label has R sort ★. See [opTyped and allR](../formal/FrontierResearch/ExtraArgument/Visits.lean).

The fixed certificate fuels bound individual checks only. Induction covers every i. The argument adapts the [first-round proof for the old stages](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/685fb365ddeea04d30f8dab8139868055673264c/formal/FrontierResearch/PairWitness/Stages.lean). All imports here are available at the stated main base.

## Literal r in the three-sort table

Use exactly e:e, r:r and rules (e,e,e), (e,e,q), (q,e,e), (r,q,e). Attempting k:ΠT:e.(r → T) → e fails. The product r → T requires T:q and the variable has only e up to conversion. [Mixed.badDeclaration](../formal/FrontierResearch/ExtraArgument/Mixed.lean) rules out this declaration in any prefix.

Instead pass the **whole type of the last argument**. Keep this one declaration fixed for all lengths.

    C = ΠA:e. A → e
    p = λA:e.λv:A.A
    k : Πa:(C → e). (a p) → e
    u = λd:L.y
    a = λb:C. b (L → X) u
    B_L(X) = Πy:X. (k a) u.

Here L is e or r. If X:e then e → X has sort e. If X also has sort q then r → X has sort e. The declaration of k is independent of the chosen X and L. In either permitted case, u has the supplied type and a:C → e. Reducing a p to L → X types the last application. The whole B_L(X) has **both** sorts e and q by the first two product rules. The argument still depends on y up to conversion. As a raw test apply a to λA:e.λv:A.v and then to e. The result reduces to y. This test only distinguishes raw terms and needs no typing.

*Finite runs.* Start with T₀ = Πz:e.e at both sorts. Put Tₙ₊₁ = B_r(Tₙ). Descending from Tₙ takes n literal r visits with zero contractions. In particular T₃ already exceeds the bound 2 in this one-declaration context. [Mixed.many](../formal/FrontierResearch/ExtraArgument/Mixed.lean) gives an R typing at both sorts at every visited term. The starting term depends on n.

*Repeating runs.* For each fixed n let B(X) be n wrappers B_r around B_e(X). The inner B_e needs only X:e and supplies both sorts for the outer wrappers. Take

    F = λg:(e → e). λL:e. (λX:e.B(X)) (g e)
    Vᵢ = Gᵢ(F) e.

First rename ★ to e in the one-sort open proof. All used axioms and rules are present. Then substitute this F exactly in R. No uniqueness in the three-sort table is needed. Each Vᵢ has R sort e and Vᵢ ↠ B(Vᵢ₊₁). The block consists of n visits at r and one at e, at the same external k. Intermediate layers have both R sorts. See [Mixed.typed, repeatable and layersTyped](../formal/FrontierResearch/ExtraArgument/Runs.lean). This includes n = 0.

The first-round restriction to the first weak-head product and literal r remains intact. The e visit separates blocks. Removing the inner B_e would require the open parameter X:e to have sort q. The finite runs do not justify a limit term.

## When the bound does survive

For arbitrary specifications [Bound.bound](../formal/FrontierResearch/ExtraArgument/Bound.lean) recovers the n + 1 bound for n declarations under a local condition on each visit. Number the variables under y from 0 for y, then 1 for the newest declaration, through n for the oldest.

* At external head i, for each 1 ≤ h ≤ i, replacing index h in a by h+1 must preserve a up to β conversion. This is a raw renaming, lifted under all binders. It fixes y and may move the last index outside Γ. For instance a may use y and declarations strictly older than the head.
* At head y, require that a cannot reduce to a lambda.

Here is why. Subject reduction and generation give the next domain an ordinary sort. Write the head's declared type up to conversion as Πv:A.B. Then B[a/v] is convertible to a product with domain Πd:L.X after the appropriate weakenings. This follows from lambda and variable generation on the last argument.

Suppose the next external head is h ≤ i. The renaming at h fixes the declared type, which can use only older declarations. Product injectivity fixes B up to conversion. If it also fixes a up to conversion, then B[a/v] is fixed up to conversion. Inject twice and undo the shifts to obtain the same invariance for X. But X reduces to a product whose body has rigid head h. Comparing that product with its renamed form forces h = h+1. Thus a next external head must be strictly older. In fact [carries](../formal/FrontierResearch/ExtraArgument/Bound.lean) shows that any exception requires changing the conversion class of a by moving that very head.

At a self head y, another visit would expose X as Πz:Y.(h b) (λc:M.z). Substituting a for z in its body must yield a product up to conversion, since y a takes another argument. An external h cannot do so. If h is z, this requires a to reach a lambda. Thus a permitted self head is last. There are at most n external heads and one final self head. The proof includes the empty chain. In particular **a = y always satisfies the restriction**, even with varying annotations and full reductions. See `Bound.self` and `Bound.boundY`.

## Verification and limits

Run from a clean checkout with Python 3.12.5 and Lean 4.33.1. Use a separate build directory per checkout and one Lean worker.

```sh
OUT="$(mktemp -d)"
export LEAN_NUM_THREADS=1
nice -n 12 python3.12 experiments/extra-argument/check.py
python3.12 scripts/check.py --experiments --receipt "$OUT/checks.json"
python3.12 scripts/reproduce.py --output "$OUT/replay"
```

The [scoped runner](../experiments/extra-argument/check.py) builds seven modules, checks [39 public theorems and two explicit statements](../experiments/extra-argument/Audit.lean), verifies exact axiom sets and replays each new module with leanchecker. Shared imports, audit and experiment registration belong to the lead. The repository replay alone does not run these checks.

The [independent named-term reducer](../experiments/extra-argument/probe.py) checks raw paths only. It compares the next domain with a separately constructed next stage, checks the projections, rejects four malformed controls and treats an exhausted one-step budget as UNKNOWN. With a limit of 48 head steps per exposure it covers eight stages per example, including mixed runs for n = 0, 1, 3 and a separate eight-visit finite r run. The mixed checks write ★ for e. The 88 visits are finite diagnostics with no randomness. [Output and source digest](../results/extra-argument/probe.json). These checks give no unbounded negative result. See [issue 68](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/68) for the exact handoff and clean replay status.

**Next question.** In this same three-sort table, does any one ordinarily typed starting term admit infinitely many visits with the annotation always the literal r, allowing internal reductions? The constructions here leave that narrower question open.
