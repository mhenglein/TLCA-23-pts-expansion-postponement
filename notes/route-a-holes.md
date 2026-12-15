# One forbidden pair covers every two-sort system

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/holes.py) · Informal. [Historical EP](../research/problem.md) remains open.

**If any two-sort system fails EP, a finite system with the following restrictions fails it.** The product operation is symmetric, single-valued and defined everywhere except on one unordered pair of distinct terminal sorts. Terminal means no outgoing axiom. Every rule with a nonterminal input returns a terminal sort. Axioms may have several outputs. The witness can be a closed product with an ordinary typing at one fixed terminal sort and **no R type on any reduct**. The translation uses at most 25 sorts on a two-sort input. It also works for the larger class below.

## Which tables fit

Write C(a,b) for the set of outputs of the ordered inputs a,b. Discard rows and columns with no outputs anywhere. For each remaining empty cell write down the pair consisting of its entire row and entire column, including the actual output sets. Require at most two distinct such pairs. If there are two, require that they differ in both coordinates.

* Every two-sort table passes. In a two-by-two active matrix two empty cells must lie in separate rows and columns.
* Assign the first pair's rows red and its columns blue. For a second pair reverse these colours. Give every unassigned active row and column its own fresh label. Write Lₐ and Rᵦ for the labels. Exactly the empty active cells meet red against blue. An unordered pair of labels at a supported cell determines its full output set. Indeed any private label determines its role, and the only remaining possibilities are red against red and blue against blue. Equal row or column labels imply equal profiles.
* Conversely, suppose active rows and columns can independently offer nonempty sets of labels. Require that every allowed encounter gives a nonempty set of outputs determined just by its unordered pair, taking the union over encounters. If only red against blue is forbidden, each empty active cell forces opposite **singletons**. Rows forced to the same colour have identical outputs in every column. The same holds for columns. This proves necessity for this scheme. Three supported diagonal cells alone are impossible. Even two identical yes/no rows missing the same active column can fail if their actual outputs differ.

Thus EP for **all finite systems passing this test** is equivalent to EP for the restricted systems in the first paragraph. Those systems pass the test themselves. [Total product tables](../research/claims/C015.md) reduce to ★. The proof below does not remove the last missing pair.

## Check permission before choosing the output

If the check happens [one binder too late](route-a-colours.md#two-failed-shortcuts), an inferred domain can reduce before the test and acquire a new sort. Instead check compatibility at the binder of x. Only the result choice can wait.

Keep the old axioms. All markers, labels, intermediate codes and the default j are fresh sorts. Add only h:red, g:G, t:T and w:Kᵢ for enough distinct keys to cover the largest output set, at least one. Only h,g,t,w have outgoing axioms among new sorts. Use symmetric entries throughout.

1. Put U(A) = h → (g → A), V(B) = h → (t → B), with unused binders. For an active row a set (G,a) to a fresh intermediate, and (red,intermediate) to Lₐ. For an inactive row set (G,a) to blue. Use separate intermediates with T and Rᵦ for columns. Leave precisely red against blue undefined. Thus U and V filter individual inputs and return their labels.
2. Give each allowed encounter Lₐ,Rᵦ its own code J for that unordered pair. Let (Kᵢ,J) run over C(a,b), repeating as needed. Use j everywhere else. No default fills the forbidden pair.

For two sorts, count two old letters, nine fixed fresh letters including j, at most two keys, four private labels, four intermediates and four paired codes. This gives the bound of 25.

**One common system also suffices.** Take disjoint copies of the constructions, one per finite passing table on numbered sorts. Share red, blue, j and the codes of red-red and blue-blue encounters. Reserve both codes and set both diagonal entries even in copies not using them. Those entries are then unreachable at the pair check in such copies. The only shared special pairs are these diagonals and the forbidden pair. Keys remain private. Give other cross-copy pairs j. The proof below still works in this countable system. Conversely a failure there uses finitely many copies in the ordinary derivation. Take those copies and the shared letters. They are closed under the operations and any R solution there would still work in the full system.

In context u:h, v:g, z:t, m:w translate the external context by y:A becoming y:E(A). In particular a free function's **declaration is translated**. For variables introduced by the translated products and lambdas use x:U(E(A)). All other new binders are fresh and unused.

    E(s)       = s                 E(y) = y           E(x) = x u v
    E(Πx:A.B)  = Π_:w. Πx:U(E(A)). V(E(B))
    E(λx:A.b)  = λ_:w. λx:U(E(A)). λ_:h. λ_:t. E(b)
    E(f a)     = E(f) m (λ_:h.λ_:g.E(a)) u z

Substituting the displayed argument lambda for x and contracting it at each x u v gives E(b[a/x]), also inside annotations. So a source step lifts to a sequence and conversion lifts by joining the original terms.

For D, work by induction with any valid translated context, using lookup and transporting weakening to leaves. At x use the calls on u,v. External context validity follows from the same induction on each successive declaration sorting. At a product the chosen rule supplies both active inputs, the two labels, the paired code and a key giving the required output. At a lambda use inversion of that translated formation to license the inner binders. At application apply first to m. Correctness and inversion of the resulting function assignment supply a sorting of U(E(A)), needed to introduce the argument lambda. Apply to it, then to u,z and reduce the assignment by the substitution equation. Ordinary assignment reduction follows from correctness, subject reduction and conversion. This does not assume R correctness of types.

## Partial reductions and R reflection

Here P and F are the inner product and lambda. Each dummy binder in the grammar is unused, including in annotations. Write H(M) = λ_:h.λ_:g.M and B(M) = λ_:h.λ_:t.M.

    P ::= Πx:U(M).V(M)                   F ::= λx:U(M).B(M)
    I ::= M m | F                        X ::= x | H(M)
    Q ::= I H(M) | B(M)
    M ::= old sort | y | Π_:w.P | λ_:w.F
        | X u v | (λ_:g.M) v | Q u z | (λ_:t.M) z

Erase the inner product and lambda to the old binders on their contents. Drop dummy binders and calls on markers. Erase I H(M) to ordinary application. External declarations are y:M, internal ones x:U(M). Erase to the respective contents and drop marker and dummy declarations.

Substitution for x by an H(N) preserves these classes and commutes with erasure by structural induction. The only contraction projecting to a root source step is F H(N), yielding B of the substituted body. Consuming m leaves F in I. Consuming u leaves the single remaining dummy lambda immediately applied to v or z. No bare F can occupy an M position. These cases and internal steps prove closure under arbitrary reductions, each projecting to zero or one step. This includes reductions in every domain.

Use [lookup proofs](route-a-trace.md#mark-a-whole-judgment) without context validity, pushing weakening to the leaves. Simultaneously induct on R proofs with these subjects.

* M has an M assignment, X has U(N), I has P, Q has V(N). Each gives the old R typing at the erased assignment. At the two intermediate calls on u the assignments are g → N or t → N. A single remaining dummy lambda has the same form of assignment by inversion. For an abstraction over a dummy, the body assignment omits it by the grammar. Assigned-type reductions preserve all shapes and project as above.
* Products g → M and t → M invert to their intermediate or blue, since g and t have their unique axioms and M can have only old literal sorts. Hence U and V invert to active labels with the corresponding old R sort proofs. A P subject forces a match and has precisely its code J. Its erasure has **each** sort in the corresponding output set, by forming with the recovered inputs. Thus Π_:w.P has an old sort and it is available on erasure. In particular no M can first acquire j by a default rule.
* At F, the body has V(N). The formation premise for its introduction is P, with the **written** domain U(M). Its erasure forms at some old sort, licensing the old lambda. Any later reduction before abstracting over w just reduces that lambda's assignment. At M m the only product assignment in M is Π_:w.P. At I H(N) the actual matches U of the domain exactly. Use old application and the erasure substitution equation. The calls on unused dummies do not change their result contents.
* Restore ordinary R rules in an R-valid erased context, using the domain proof before a product body and the product proof before a lambda body. No subject reduction for R is assumed.

For failure take [an R-valid context and D-sorted term with no R-sorted reduct](2026-12-14-cofinal-sort.md). Close E of the term over the translated declarations including the four markers by ordinary single products. The innermost old declaration pairs with the old body sort to give j. Each remaining declaration pairs with j to give j. If there are no old declarations the w binder already gives j. All remaining outer steps give j. Any R proof of any reduct sorts its body by inversion. Reflect under the reduced declarations in the lookup presentation. Each erased declaration is below its original, so the original variable itself has that assignment by R type reduction. Substitute those variables in order [as before](route-a-colours.md#why-one-closed-product-suffices) to contradict loss in the original context. The literal j cannot contract, excluding both endings.

## Loops requiring arbitrarily many outputs

In p:0→0 use the [C018 stages](2026-12-14-loop-body.md) with operator X ↦ p F(X), where F is the product below. In table 2169 use 0:0, 1:1 and 000, 001, 010, 111. Write A = X→X.

    F(X) = Πk:A. Πf:((1→A)→1). f (λd:1.k)

For X:0, A has both sorts. The f declaration uses A:1 and the outer formation at 0 uses A:0. The body is normal and R-sorted at 0. The stages keep sort 0 cofinally by [open-body recovery](route-a-returns.md#statement-and-forward-proof), inlining the operator by one contraction. The free p is fixed. Closing by Πp:(0→0) preserves this conclusion. No normal form exists, since each stage exposes p F of the next stage and the neutral head and products persist to every depth.

**No reduct even admits an ordinary typing by renaming sort occurrences into a functional table mapping back.** Require a map preserving axioms and rules and giving back the exact reduct, with no term changes. From any reduct of the closed product, join with the finite unfolding exposing the first p F and then p at each of the four copies of X. All these heads persist, including under the f declaration. The path lifts through a renaming by copying names at substitution. Preserve a putative ordinary typing by subject reduction.

In the lift the declaration of p is a fixed arrow of two literals. Every one of the four p calls therefore has the same literal assignment up to conversion. Both A occurrences need the same ordered pair of inputs. But after mapping down, p demands F at 0, so k's domain must form at 0. The 1→A in f's domain requires A:1. Two different outputs at the very same lifted inputs are unavoidable. This argument uses the common variable, even if all literal occurrences were initially renamed independently.

**Arbitrary multiplicity with one forbidden pair.** For n ≥ 2 take labels c₀ = 0, c₁,…,cₙ₋₁. Use single axioms 0:0, h:red, m:I₀. Apart from the displayed identification all names including blue are distinct. Use symmetric rules with (0,0) giving exactly these n labels. Leave red against blue undefined. Set (red,Iᵢ) to Iᵢ₊₁ modulo n, (Iᵢ,cⱼ) to 0 for i=j and blue otherwise, and all remaining entries to 0. This input system has a multivalued product entry.

    m₀ = m        mᵢ₊₁ = h → mᵢ        Dᵢ(A) = h → (mᵢ → A)
    F(X) = D₀(A) → D₁(A) → … → Dₙ₋₁(A) → 0

Use the same normal open operator p F(X). Each Dᵢ forms at 0 exactly when A has sort cᵢ among the outputs of (0,0). Thus the same cofinal recovery works. Exposing the 2n inner p heads as above forces at least n outputs at one input pair in **any** such lift of **any** reduct. This excludes bounded multiplicity by renaming. The translation above changes the syntax and can still make the product rule single-valued.

## Replay and limits

Run `python3.12 -B experiments/route-a-closure/holes.py` with Python 3.12.5.

* The criterion and a separate enumeration of possible endpoint colours agree on all 4,096 two-sort tables and on [1,024 cyclic samples](../experiments/route-a-closure/hunt.py) per larger size, seeds 230136 + size. The construction recovers every ordered output set on all 4,096, 849 of the three-sort samples and 890 of the four-sort samples. Among all 512 three-by-three support matrices, 356 pass with a common output and 203 with distinct outputs per supported cell.
* On ten two-sort tables the [literal checker](../experiments/route-a-closure/audit.py) checked 3,150 inputs, 5,110 input/reduct cases, 3,200 step projections and 165 sorted closed products including 135 changed declarations. Closure cap 5,000. Controls include the late-domain false positive, a free function whose declaration must be translated, and failure of [Reforms](../research/claims/C015.md) even here. For the latter take 0:0, 0:1, 1:1, 000, 111 and A = (λz:0.z) 0. With y:V(A) the product U(1)→V(0) forms but U(1)→V(A) does not. The lambda succeeds by reducing y's assignment.
* For the first operator, ask for R sort 0 of the initial open stage in p:0→0, then every direct contraction and the six unfolding prefixes, 18 distinct targets. Eight assignment candidates per lambda left 136 source queries unknown. At 64 the checker resolved them all and agreed with the [necessary table](route-a-tables.md#searching-whole-families-at-once), adding a separate free query for the single external declaration. Its 288 sorts and 290 facts also give positive source and target replays. Of 51 minimal accepting two-sort tables, 11 are functional. Of 757 accepting two-sort tables, 261 contain none of those 11. All 18 targets also succeeded on each of the 757 and on all 961 and 1,021 accepting larger samples. These counts concern this operator only.
* In 2169 the marked loop passed all 27 head prefixes projecting to six source steps. A preliminary loop exhausted comparison depth 64. The replay uses depth 256, 800,000 nodes, 96 head steps per exposure, six assignment choices and 60,000 queries. For n = 2 through 8 deleting any one of the n outputs broke the normal open body in the literal checker (35 deletions).

**Remaining question.** Can a system with one forbidden pair lose all R typings permanently? No tested loop did. A bounded search cannot exclude a loss. General tables can still have three or more incompatible profiles, outside this encoding.
