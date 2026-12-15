# Only mismatches between terminal sorts need be forbidden

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Tests](../experiments/route-a-closure/colours.py) · Informal reduction of the [full historical question](../research/problem.md). No solution claimed.

**Universal EP fails iff the following happens in some finite system of the form below.** A closed product has an ordinary typing at a designated terminal sort, yet no reduct of the product, including itself, has **any** R type.

* The product rule is a symmetric partial function. Even the diagonal is total.
* The only undefined pairs join two disjoint groups of terminal sorts with different labels. Terminal means no outgoing axiom. Every rule with at least one nonterminal input returns a terminal sort.
* The original axioms stay arbitrary. The construction adds one single-valued axiom and two outputs at one more fresh sort. It does **not** give functionality of the whole specification.

[C015](../research/claims/C015.md) already reduces total product tables to ★. Extending that conclusion to these gaps would reduce the entire question to ★. This leaves arbitrary non-normalizing terms.

## Two failed shortcuts

**Separate sort occurrences.** In two-sort table 1059 take just 0:0, 0:1 and rules 001, 110 (inputs then result). Consider

    Πf:(0→0). Πg:(0→0). Πx:0. (f x → g x).

The innermost arrow has sort 1. Moving outwards gives 0, 1, 0. The domain of g's type must use 0:1 and that of f's type must use 0:0. Giving every occurrence of a literal its own name in a functional system mapping back by a rule-preserving map cannot work. The same x is passed to both, forcing the two renamed domain literals to agree. This rules out every lifted derivation, including alternative output sorts. With just e:e and rules eep, eeq, pqe take K = e→e. The closed (λh:(K→K).e) (λz:K.z) has sort e. In any functional lift the written annotation on z has just one sort. Lookup and normality force a diagonal rule on that sort, whose image would require pp or qq. Neither is allowed.

**Check the missing pair one binder later.** Take 0:0, 0:1, 1:1 and rules 000, 111. Put A = (λz:0.z) 0. Under y:1, the term λx:A.y has no D type. A has only sort 0, and 1 only sort 1. Try inserting λd:2 before every lambda, supplying t:2 before every argument. Add 2:3. Use 00↦4, 11↦5, 34↦0, 35↦1 and output 3 otherwise, except for the missing 33. The new type of the inner lambda initially uses the translated A. Before introducing d, reduce that domain to 0. Now 0:1 allows 11↦5 and 35↦1. This admits a false typing. The repair checks compatibility at the binder of x itself.

## A finite table

Take any nonempty finite source P. Use fresh, mutually distinct sorts throughout. Keep Ax. Add h:H, w:k₀ and w:k₁. All new sorts besides h and w are terminal. Write a,b,c for old sorts.

1. Start W₀ = w. At stage i take the possible output sorts of Wᵢ. To increase their number, put Wᵢ₊₁ = Wᵢ → Wᵢ. For every unordered pair with repetition from the current set give a distinct fresh output. Both occurrences admit their choices independently, so these are exactly the R sorts of the **written** Wᵢ₊₁, in every valid context. They grow as 2, 3, 6, 21, … . All Wᵢ are closed normal terms.
2. Stop at W with enough outputs K to list, for each b, every (a,c) with Ru(a,b,c). Use fresh left labels Lₐ and right labels Rₐ꜀ for occurring choices. Set (H,a) ↦ Lₐ. For each b let (K,b) range over the corresponding Rₐ꜀ as K varies, repeating entries as needed. Use a right label ⊥ with no matching left label for an empty list.
3. Give (Lₐ,Rₐ꜀) output c. Leave all other left/right pairs undefined. Reflect all entries across the diagonal. On every pair still unmentioned give a fixed fresh terminal sort j. The stages and roles are disjoint. No fallback applies to a mismatch.

Inputs keep their order through their **different roles**. A left label from a and a right label from b can combine to c precisely for Ru(a,b,c). A right label alone need not determine b. The separate left and right groups prevent the symmetric table from reversing the source inputs. In the failed shortcut's source, filling even the missing L₀,R₁₁ pair with j would let the translation of Πx:A.1 have a sort.

## Translation and ordinary typing

Write U(A) = Π_:h.A and V(B) = Π_:W.B. In context u:h, t:W translate each old declaration x:A to x:U(E(A)). Use fresh unused dummy binders d,v throughout.

    E(s)        = s
    E(x)        = x u
    E(Πx:A.B)   = Πx:U(E(A)). V(E(B))
    E(λx:A.b)   = λx:U(E(A)). λv:W. E(b)
    E(f a)      = E(f) (λd:h.E(a)) t

Substituting λd:h.E(a) for x in E(b) reduces to E(b[a/x]). Contract its call at each old x u, including those in annotations. Thus an old contraction lifts to a finite sequence, and ordinary conversion lifts.

Every D judgment lifts with the displayed translation on both subject and assignment. Induct on the proof. The marker context is valid. Start and weakening form U(E(A)) using H and the old sort, and apply x to u for lookup. At a product choose the K coding its rule. At a lambda invert the translated product premise to form V(E(B)) for the inner introduction. At an application the translated function has a product assignment. Ordinary correctness and formation inversion give a sort of its domain U(E(A)), needed to abstract d over E(a). Apply twice and reduce the resulting assignment by the substitution calculation. D admits assignment reduction by correctness, subject reduction and conversion. Ordinary conversion uses the translated sorting premise. This argument does not assume an R-sorted domain at an R application.

## Erasing partially reduced terms

In the following grammar x denotes an old variable. Markers and dummy binders are excluded from that class. Old declarations have shape x:U(M). Dummy declarations may be inserted in scope.

    M ::= old sort | X u | Q t | Πx:U(M).V(M) | λx:U(M).λv:W.M
    X ::= x | λd:h.M
    Q ::= M (λd:h.M) | λv:W.M

Erase the two paired binders to the old single binder, X u and Q t to the erasure of their function, and each dummy lambda to its body. Erase the application in Q to ordinary application of the two erasures. Drop marker and dummy declarations and replace x:U(M) by x:|M|.

Substitution of an X expression for an old variable preserves all three classes and commutes with erasure, by structural induction. Only X has a variable case. The contraction inside Q replaces the paired lambda applied to λd:h.N by λv:W.M[λd:h.N/x], projecting to one old contraction. The contractions at X u and Q t erase to equality. All other steps are internal, including changes to binder domains. Thus each step projects to zero or one old step. Different copies can pause independently. U and V persist under reduction with only their contents changing.

**R reflection.** As in the [earlier marking argument](route-a-trace.md#mark-a-whole-judgment), push weakening to lookup and axiom leaves, temporarily ignoring context validity. Simultaneously induct on these R proofs.

| Subject | Assignment | Result in the erased lookup context |
| --- | --- | --- |
| M | an M term N | the erased subject has type \|N\| |
| X | U(N) | the erasure has type \|N\| |
| Q | V(N) | the erasure has type \|N\| |
| U(M) | Lₐ | the content erases to a term of sort a |
| V(M) | Rₐ꜀ or ⊥ | the content erases to a term of some sort b selecting that label |

* Lookup, old axioms and the dummy lambdas give the first cases. At a dummy lambda its body assignment is an M term, so the dummy cannot occur there. For U and V use the exact possible sorts of h and W. At a paired product the last two rows force a match and an actual old rule for the ordered inputs. At a paired lambda the Q premise gives V(N), making the product premise a paired product. Reflect both premises and introduce the old lambda.
* For the application in Q the function has a product assignment. Its only M parse is paired. The actual has precisely the first domain U(A). Erase, apply, and use the substitution equation. At X u or Q t the dummy substitution changes nothing. Assignment reduction uses the projection above. Literal results cannot change.
* In an R-valid erased context restore the leaves by start and weakening. At a product use the domain first. At a lambda use the product premise first, then formation inversion to validate the body context. For translated contexts, invert validity and reflect each U premise from oldest to newest. This also reflects both historical endings, including the target's sorting premise and the direction of its reduction.

**Why C015 alone does not finish the proof.** In the repaired table for the late-check example, use the raw A = (λz:0.z) 0. In context y:V(A), the type Πx:U(1).V(0) forms by 111 in the original table and the corresponding labels here. Under x:U(1) the variable y has type V(A) convertible to V(0). But Πx:U(1).V(A) has no ordinary sort. The domain forces left index 1 and the codomain right index 0. This violates [Reforms](../research/claims/C015.md#a-sufficient-hypothesis-for-restoring-sort-names). The lambda itself admits R by reducing the assignment of y to V(0).

## Why one closed product suffices

If universal EP fails, [C024](../research/claims/C024.md) supplies a failing finite table. By [cofinal sorting](2026-12-14-cofinal-sort.md) there is an R-valid Γ and Γ ⊢D T:p such that no reduct of T has an R sort. Take the lost reduct of the R-sorted input and use ordinary subject reduction.

Form a closed product by binding the **translated context**, including u,t, around E(T) in order, with ordinary single products. The innermost result starts at p. The first old declaration from the inside has domain sort Lₐ and pairs with p to give j. Subsequent ones pair with j to give j. If there are none, the t binder pairs K with p and may give a right label. In both cases the final u binder gives j.

Any reduct of that product still displays the context. Invert a putative R proof, necessarily at a sort. This sorts the body under the reduced declarations. Erase in the lookup presentation. Each reduced old declaration is x:U(N) with A ↠ |N| for its original A. Assign x itself in Γ at |N| by lookup and type reduction. In order these assignments interpret every erased lookup in Γ, so exact substitution restores an R sorting there of the erased body, a reduct of T. This contradicts the chosen loss. No R context conversion towards a reduced domain is assumed. Conversely failure at the closed product defeats both endings since j is irreducible.

## Checks and limits

Run `python3.12 -B experiments/route-a-closure/colours.py` with Python 3.12.5. The two failures above are controls. All 4,096 two-sort tables and 1,024 [sampled cyclic tables](../experiments/route-a-closure/hunt.py) per size three and four (seeds 230136 + size) reproduce the ordered triples. Larger tables were sampled only.

* On 12 tables the [literal checker](../experiments/route-a-closure/audit.py) compared full assignment sets on 3,792 inputs and 4,752 input/reduct cases. Erasure checked 1,380 steps. There were 75 sorted closed product cases with 60 changed declarations. Closure cap 5,000. No failure of a bounded search counts as exclusion.
* On 1563 and 4095 the encoded [C018 loop](../experiments/route-a-closure/loops.py) exposes a product after 13 steps projecting to six. The initial 24,000-node limit stopped the raw path. At 400,000 the old checker exhausted 60,000 queries at the endpoint. Keeping only variables used by the term and recursively by their declarations reduced the counts to 327 and 339. The positive checker renames back by weakening, and agreed with complete assignment sets above. It accepts all prefixes with six assignment candidates per lambda and 96 head steps. These checks establish no general termination claim.

The reduction leaves the global question in a concrete form. Can failure persist when the only missing rules compare two terminal labels? A purely local scheme with independent left and right sets cannot in general replace them by one gap. If only (i,i) has outputs for each of n input letters, choose one matching witness pair per i. The n left witnesses must be distinct, as must the n right ones, and all n(n−1) ordered cross pairs must be absent. A different argument is needed to pass to the total case.
