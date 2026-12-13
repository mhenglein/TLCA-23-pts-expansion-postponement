# If postponement fails, one five-node type suffices

13 December 2026 · TLCA-23-pair-witness · [issue 62](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/62) · base `709d0ebafd00a586b90e6f0bba708c5a404ef2a6`

**The historical question remains open.** I found no negative instance. I proved a reduction to a finite specification with one possible assignment to the two-variable call. That assigned type is β-normal and has the least possible number of syntax nodes for failure. There is no bound on the declarations, the size of the specification, or the lengths of reductions in them.

The [problem](../research/problem.md), [C019](../research/claims/C019.md) and [Q017](../research/questions/Q017.md) are unchanged. D uses ordinary conversion. R allows reduction of assigned types. Historical EP preserves Γ, m and T in each D judgment m:T. It asks for R at T or one final expansion from an R assignment C with T ↠ C and T itself R-sorted. I do not use the reversed printed rule.

**Route.** First bound every assignment by a single open codomain. Then make that codomain normal and force a particular sort on a reduct of one declaration. Force a single substitution by a one-step join. Finally go back through [C029](../research/claims/C029.md) and [C041](../research/claims/C041.md) to check that the restrictions preserve the universal question. Try to break the construction using a strict domain mismatch, incompatible sort choices and a nonnormalizing stream.

## The finite test

Take any finite nonempty sort table P and an old sort e. First keep only tables with the [C041 obstruction](../formal/FrontierResearch/Component.lean). A rule (p,s,t) sends t to p with a parity flip and to s without one. Some sort t must have an odd return and an axiom t:u. There must also be a rule (_,u,_) or a rule (u,v,w) with v,w in the same strongly connected component as t. This is a necessary filter on the **original** table.

1. Add e:e and every (p,e,e) for old p. Call this table P₀.
2. Add two fresh sorts q and r, the axiom r:r, and precisely (e,e,q), (q,e,e), (r,q,e). Call this P₁. Thus q has no incoming or outgoing axiom. A rule starting at r must take q next. The pair (e,e) has two possible results.
3. In P₁ choose any context Γ and terms A,t,a,I satisfying the next display. A name after a colon in a context is a declaration. All displayed typings here are R. Write □I for Πw:e.I with w fresh and unused.

```text
J = t[a/z]                 I → J            (one compatible β step)
V = □I                     Γ ⊢ V : q
U = (λz:A.□t) a            Γ ⊢ U : e

K = (r → V) → e            Δ = Γ,k:K
W = (λj:K.Πy:V.j (λd:r.y)) k
Ξ = Δ,x:U,f:W              N = k (λd:r.x)
```

Here → in K denotes a nondependent product. Everywhere else → denotes one β contraction, ↠ zero or more, and ≡ conversion. Reduction includes changes inside annotations and under binders. The variables k, j, y, d, z, x, f are fresh at their binders. The context for the two input sorts in C019 is **Δ**. There W:e and U:e. In Ξ the call f x has type N and **every** R assignment to it equals N. The following are equivalent.

- In Ξ some assignment of f x has an R sort.
- In Γ some reduct of U has R sort q.
- In Γ some reduct of J has R sort e.

Historical EP for every specification is equivalent to this test always succeeding. The stronger negative form below even fixes the position of the step in I. These are implications between universal statements. A failure over one signature may give a new witness over another.

Lean uses newest-first contexts. Unqualified declaration names below belong to `FrontierResearch.PairWitness`. See [FiniteTest and criterion](../formal/FrontierResearch/PairWitness/Finite.lean), [Test and fork](../formal/FrontierResearch/PairWitness/Fork.lean), [Bad, failure and refute](../formal/FrontierResearch/PairWitness/Failure.lean).

## Why all possible results are covered

**Any pair.** In an arbitrary specification, suppose W and U are R-sorted in Δ. If f x is R-typable, generation gives reducts W ↠ Πy:L.D and U ↠ L after undoing two fresh positions. By weak-head standardization W reaches a first product Πy:A.B by root or function steps only. Every reduction to a product factors through this first product with its *actual endpoint*. To see why, project the first head step over that reduction. If the head step survived, the final term would still be an application. Iterate along the head path. Product inversion now gives A ≡ U. For each assignment the reduced codomain and any trailing type reductions therefore give a reduct of B[x/y].

Conversely join A and U. Reduce the two variable types to the common domain, leaving B intact. This types f x at B[x/y] and then at every reduct. The exposed product need not have an R sort. In de Bruijn syntax B already lives one position above Δ, so after replacing y by x only weakening past f remains. Strengthening a reduct of that weakening deletes f without an inhabitant of W. This gives the equivalent sort test on B in Δ,x:U. See [exposure, principal and answer](../formal/FrontierResearch/PairWitness/Principal.lean), [head factorization](../formal/FrontierResearch/TwinStream.lean) and [Thin.drop](../formal/FrontierResearch/Thin.lean).

**One normal type.** In the construction, K:e follows from (r,q,e) and (e,e,e). Under y:V the abstraction λd:r.y has type r → V by (r,q,e). Its use by j has type e. Forming the product over y uses (q,e,e). Abstraction over j and application to k give W:e. Its first head step exposes Πy:V.k (λd:r.y). The domain V joins U in □J. The preceding paragraph gives f x:N, with no other assignment since N cannot contract.

Suppose N has any R sort. After deleting f, invert the application and the introduction of λd:r.x through all type reductions. At introduction the annotation r has only sort r. Product formation forces the body type of x to have sort q. Variable generation makes this type a reduct of weakened U. Three applications of strengthening remove d, x and k, giving U ↠ X with Γ ⊢R X:q. In reverse, introduce the abstraction using X at q. Join X with V and reduce just the two arrow codomains to apply k. The join need not itself be R-sorted. See [input, unique, extract and exactTest](../formal/FrontierResearch/PairWitness/Terminal.lean).

**A lower bound.** Count each variable or sort as one node and each Π, λ or application as one plus both children, including annotations. Every assigned type of an R application is D-sorted by [Pair.appSort](../formal/FrontierResearch/Pair.lean). By [C043's Bare.restore](../formal/FrontierResearch/BareResult.lean) any lambda-free such type has an R sort in this R-valid context. A D-sorted type with fewer than five nodes is lambda-free. A lambda at the root cannot have a sort, and a composite child takes at least three nodes plus its parent and sibling. Every reduct is again an assignment. Thus a failure excludes **all** lambda-free reducts and **all** reducts of fewer than five nodes. N has exactly five. This is a conditional bound on the assigned type alone. See [minimal and lowerBound](../formal/FrontierResearch/PairWitness/Minimal.lean).

**The join.** Project the root step U → □J over any U ↠ X with X R-sorted at q. The surviving-step case is an application, impossible by [C026](../research/claims/C026.md) since q has no outgoing axiom. In the contracted case □J ↠ X. Inverting the product formation at q forces its body at e. Remove the unused binder w by strengthening. This gives J ↠ Y with Y:e. Conversely □Y:q follows by (e,e,q). If t:e under z:A and any reduct of a has R type A, ordinary capture-free substitution in R already gives such a Y. See [forceBody, fork and matched](../formal/FrontierResearch/PairWitness/Fork.lean).

## Why this still tests the whole historical problem

**Forward.** By C019, EP gives a sorted result for every such pair. This uses the actual R typings in Δ, including the weakenings of U. No axiom for q is needed.

**Reverse.** Work first in any old P₀ with e:e and (p,e,e) for each old p. Take an R-typed call F a with F = λz:A.b. Generation gives b:B under z:A, a sorted introduction product Πz:A.B, a:L and A ↠ L. Extend the context by fresh h:Πz:A.Πv:B.e using those old rules. Weaken the inputs across h and put

```text
I = h a (F a)               t = h z b
J = h a b[a/z]              I → J in the last argument
```

Both h and F can reduce their domain A to L while keeping B. This gives I:e. Under z:A we have t:e. Forming □t and applying its abstraction at a gives U:e. In particular, this construction never assumes b[a/z]:B[a/z] in R or an R sort on B[a/z].

Embed the old sorts in P₁. The test applies since I:e gives □I:q. A positive answer gives an R-typable reduct of J. Map both fresh sorts back to e. All new axioms and rules project to old facts. This maps arbitrary reductions and typings back into P₀ with the original J and context at their start. Every reduct of J still has form h v c where a ↠ v and b[a/z] ↠ c. Application generation gives an R type for c. Delete the fresh h by strengthening. This proves the direct-call test of C029. See [projectRecover and restrict](../formal/FrontierResearch/PairWitness/Lift.lean) and [construction, calls and fixed](../formal/FrontierResearch/PairWitness/Calls.lean). The technique of checking b through h uses [C032](../research/claims/C032.md).

**Finite support.** By C029 it suffices to handle direct calls in [Ω](../research/claims/C024.md). Number the finite support of the R proof, retaining the distinguished e of Ω, Γ and the exact contractum. The auxiliary syntax used to retain e and the contractum is only a finite list of required sorts encoded by an application. It has no typing premise. Apply C041 to this numbered table *before* adding any rules. If there is no obstruction, EP there gives recovery immediately. Otherwise add the old column and apply the preceding construction. Decode the resulting derivation in Ω. Each added rule maps to an actual rule of Ω. Decoding fixes the context and starting contractum exactly. The output type is free. See [fromCalls and criterion](../formal/FrontierResearch/PairWitness/Finite.lean).

**Stronger necessary witness.** By classical contraposition of `fromCalls`, failure anywhere gives some filtered P₀ with a direct call whose b[a/z] has no R-typable reduct at any type. Fresh h cannot supply such a reduct by strengthening. The two new sorts cannot supply one either by projection. Consequently in P₁ even J has **no R-typable reduct at any type**, since its rigid head h preserves its last argument. Still J:e in D by subject reduction on I. Now `fork` excludes every sorted assignment of f x. Also U cannot reduce to V by `exactTest`, V cannot reduce to an application, and no reduct of a can have R type A by `matched`. The Lean predicate [Bad](../formal/FrontierResearch/PairWitness/Failure.lean) includes all these negatives and the required positive inputs. The theorem `build` turns one certified failing direct call into such data. The theorem `failure` gives existence conditionally, not a computable example from an arbitrary denial of EP. Conversely `refute` takes any Bad instance to failure for that very specification.

## Attempts to make the negative persist

**The stream.** Take the old one-sort table ★:★, (★,★,★). In [C018](../research/claims/C018.md) write Tᵢ for [DemandTest.W i](../formal/FrontierResearch/DemandTest.lean). Every Tᵢ is R-sorted at ★. Here is a proof which avoids subject reduction for R.

- Extract typings of the two initial functions and δ from the certified seed. If λz:A.b has some R type and y: A under x:A, then λx:A.(λz:A.b) y has an R type. Use the original introduction and substitute y exactly in the sorted codomain. Two fixed open arguments, plus and shift, are checked by `Certify.sound` with fuel 25. Induct on i for the two function sequences.
- Ordinary subject reduction from Tᵢ to its frame and three domain inversions give the next ordinary typing. Combine the R typings of the constituents along the applications. Use ordinary uniqueness in this one-sort system and join at each domain. Recover the R sort from the ordinary sorting. Only the two fixed argument checks and their context certificates use the indicated fuel. The induction has no stage cutoff. See [Stages.typed](../formal/FrontierResearch/PairWitness/Stages.lean).
- Rename ★ to e. The frame for X = Tᵢ₊₁ is Πk:((X → X) → e).k (λd:X.d). Three domain edges reach X. The product count used by [TwinStream.depth](../formal/FrontierResearch/TwinStream.lean) is monotone under reduction. Iterate to reach arbitrary depth, then join with any given reduct. It has a strictly deeper reduct. Thus no Tᵢ has a normal form.
- Tᵢ itself cannot have ordinary sort q because it is an application. Its frame has R sort q using (e,e,q). Even choosing any compatible R-sorted V:q therefore gives a positive answer. The same holds for any **finite tree** of independent full frame unfoldings of the three copies of X. The two arrow components join separately with the identity annotation. This does not cover arbitrary internal β reductions of the stages. See [grows and escape](../formal/FrontierResearch/PairWitness/Stream.lean) and [Copy, copies and independent](../formal/FrontierResearch/PairWitness/Copies.lean).

**Strict mismatch.** The concrete finite table has e:e, r:r and exactly the four rules (e,e,e), (e,e,q), (q,e,e), (r,q,e). In the empty context let X = Tᵢ renamed to e, A = (λu:e.e) X, a = e and b = Πv:X.z under z:A. Then b[a/z] = Πv:X.e has no normal form. It has R sort e. First use I = (λz:A.b) e and t = b. Then repeat the test with h:Πz:A.Πv:e.e and the exact I,t of the stronger negative form. Both U and V contract in one step to the same product, neither reaches the other, and a has no reduct typable at A. In the second test J still has no normal form. Both calls have a sorted result. As a negative control e e has no R assignment at all. See [strict, mismatch, passing, noNormal and repeated](../formal/FrontierResearch/PairWitness/Controls.lean).

**Trying to force the demand forever.** In P₁ let a visit from m to X mean that the first weak-head product reached from m is literally Πy:X.f (λd:r.y) for some f. No infinite chain starts at any D-typed m. This excludes a simple recursive use of the sort constraint.

1. Every D term of sort q is a product. Here q is Lean's last and r is testSort. The proof uses both missing axiom directions. The assumption noneIn excludes every axiom p:q, so the term cannot be a sort. Gate.terminal excludes every q:p. This excludes a variable because a variable's assigned type is itself sorted, and excludes an application by C026. A lambda cannot have a sort. [Proof](../formal/FrontierResearch/PairWitness/Descent.lean#L36-L47) · [Gate](../formal/FrontierResearch/PairWitness/Terminal.lean#L12-L22)
2. Give the syntax a finite record by induction. At Πy:A.B, if A reaches a product store its first exposed product and a record for it obtained by head transport from the smaller domain record. Otherwise, for each literal B = f (λd:L.y), store an ordinary sort of L different from r. Indeed, if the introduction used r, its body type would be a product of sort q convertible to weakened A. Confluence and head standardization would give the missing product of A.
3. The latter condition survives typed substitutions. An older variable weakened past y cannot supply a new occurrence of the bound y in the displayed position. Reflect the pattern back through substitution and transport the sort of L. This also covers annotations that become literal r only by substitution, since r has no other sort. Store records for children in either case. Prove transport under typed renaming and then typed substitution by induction on records, requiring records on substitution images. At a head contraction the argument already carries its record. Use ordinary conversion for the parameter and ordinary subject reduction along the path. See [Skip.map, Safe.subst and Safe.head](../formal/FrontierResearch/PairWitness/Record.lean).
4. The literal annotation r rules out the second case. On each further visit uniqueness of the first product selects a strict subrecord. This is accessibility of the visit relation. See [accessible and finite](../formal/FrontierResearch/PairWitness/Descent.lean).

The proof does not allow extra contractions inside an exposed product before testing the pattern. The C018 frame uses λd:X.d, which returns its own binder. It is outside this relation.

### Allowing arbitrary reductions inside the product

There is a second obstruction when f is a variable. This includes the exact head k of the five-node assignment. It works for every specification, without any condition on sorts. It also permits the annotation L to vary freely at every step.

Start at a D-typed term in a fixed prefix Γ. At each visit reduce anywhere, including under binders, until the term is Πy:X.k (λd:L.y). Require k to be just one variable, possibly y. Continue at X in the **same** Γ. In a context of n declarations there are at most n + 1 visits. See [Rank.older, self, bound and finite](../formal/FrontierResearch/PairWitness/Rank.lean).

- When k is external, its declaration can mention only older variables. Ordinary generation shows its type convertible to a product whose domain is Πd:L.X, with the appropriate shifts. The use of y in the lambda body forces this X by variable generation. Rename the variables at least as new as k, moving each by one position and fixing all older variables. The declaration is unchanged. Apply product injectivity twice and undo the shifts to see that the renamed X is convertible to X. If the next visit uses an external head, this variable must be fixed by that renaming. In fact confluence and product inversion equate the heads of the two variable applications. Thus successive external heads are strictly older.
- When k is y, its application has a sort as type. Another visit would give X ↠ Πz:Y.h (λc:M.z). Invert the type of y and substitute λd:L.y in that codomain. Its result must be convertible to a sort. If h is z the application contracts to y. If h is external the application keeps its variable head. Neither is convertible to a sort. This visit must therefore be last.
- Ordinary subject reduction and product inversion supply D typing of the next domain. There are at most n external heads and at most one last use of the bound head. No R subject reduction is used.

The [positive control Rank.long](../formal/FrontierResearch/PairWitness/Rank.lean) realizes n visits in n declarations whenever e:e and (e,e,e) hold. Start with e. Extend by a variable of type (e → X) → e and take W with r = e and V = X using the raw constructors above. Each new product appears after a root contraction. This uses the raw expression for W independently of the terminal-sort rules. All n heads are external. I do not claim that the extra visit is attainable.

The two obstructions have different scope. The first allows an arbitrary function but requires the first product to have a literal annotation r and the indicated body. The second allows full internal reduction and arbitrary annotations but requires a variable directly applied to the indicated abstraction. A preceding argument to the function can carry newer variables into its type, so the renaming argument would need further justification.

## Independent checks and scope

The [diagnostic](../experiments/pair-witness/probe.py) compares graph traversal with transitive closure on twice the sort set. It covers all four one-sort tables and all 4,096 labelled two-sort tables. Of the latter, 510 are excluded, 181 have only the active obstruction, 44 only the binder obstruction and 3,361 both. Among the 3,586 retained, 3,078 have multiple axiom targets or multiple results for a rule input. Checks include simple types, the mixed one-way example, System F, the one-sort loop table and the four relevant sorts of ManySorts. Passing the filter does not predict failure. See [ComponentTest](../formal/FrontierResearch/ComponentTest.lean) and [two different assignable results](../formal/FrontierResearch/PairTest.lean).

An independent de Bruijn reducer checks the first strict mismatch with X equal to e, (λu:e.e) e and Πv:e.(λu:e.u) v. It contracts in both children of every constructor. The closures of W have 12, 72 and 72 states, with 3, 8 and 8 products. All yield only N. This is a raw syntax check without typing inference. The limit is 5,000 states per closure. No limit was reached. There is no random seed. [Exact output and source hash](../results/pair-witness/probe.json). Counterexample search remains **UNKNOWN**.

Two internal readers checked the terminal construction and the finite reduction or controls. An initial attempted repair assumed U ↠ V or allowed (r,e,e). The strict join and the actual rule table exclude both. The second reading checked the projection, context recovery, stage argument and limited descent relation. These are internal checks only.

Run from a clean checkout with Python 3.12.5 and the pinned Lean 4.33.1. Choose fresh output paths outside the source tree.

```sh
OUT="$(mktemp -d)"
export LEAN_NUM_THREADS=2
nice -n 8 python3.12 experiments/pair-witness/check.py
nice -n 8 python3.12 scripts/check.py --experiments --receipt "$OUT/checks.json"
nice -n 8 python3.12 scripts/reproduce.py --formal --output "$OUT/replay"
```

The [scoped check](../experiments/pair-witness/check.py) compares the diagnostic against its recorded output, builds all 15 scoped modules, audits [52 selected declarations](../experiments/pair-witness/Audit.lean) allowing only propext, Classical.choice and Quot.sound, and runs the kernel checker on each new module. The original branch required this scoped check. The [combined verification](../reviews/pair-witness.md) now includes the imports, exact inventory and separate diagnostic. The exact handoff revision, replay status and ownership release are in [issue 62](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/62).

**Next question.** Can the descent bound survive one preceding argument, with full reductions to Πy:X.(k a) (λd:r.y)? Here a may contain y. The two proofs above do not settle this case. This leaves the unrestricted problem open. The proof does not use the Q038 wrapper or modify the separate restricted substitution argument.
