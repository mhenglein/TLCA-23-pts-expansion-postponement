# Independent checks of C074

14 December 2026 · [Issue 105](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/105) · [Claim and proof](../research/claims/C074.md) · [Exact rules](../research/problem.md) · [Proof commit 2633636](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/263363630f0d855b53bfc07058507c86417bae7e)

## Mathematical reading before Lean

A separate Codex reader worked from the problem, C030, C073 and proposed rules without consulting Lean. It objected that the identity body x cannot return an argument whose image has only an ordinary typing. In (λx:A.h x (x e)) y, replacing only the second occurrence would leave the first unsupported. Both objections apply to a rule without a restriction on occurrences.

For the skipped rule x is outside K. No direct lookup can use it. A tree test or a further permitted contraction must account for it. An ordinary image is essential even then. For example take just s:s and the rule (s,s,s), and add a second sort t without an axiom. A well-typed source f x with x:s and f:s → s could be mapped syntactically to (λz:s.t) s and then to t. The required ordinary map prevents this spurious sorting.

A second concern was assuming the R validity of Δ,x:Aσ. The target of a **contracted** call stays Δ. Only the source context grows. The ordinary substitution proof extends with the new image. An uncontracted lambda uses a different extension with the transformed annotation, and that annotation gets an actual R sort from the domain induction. [Image extensions](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeTyping.lean#L24-L98)

The reader accepted the separate retained rule subject to raw substitution and projection. In one reconstruction the reader put T below Lσ before the join. The premises give the two paths Aσ ↠ T and Aσ ↠ Lσ ↠ U. We use confluence at **Aσ** and normality of T. This gives U ↠ T. A reduction from Lσ to T is not a premise. [Actual call proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeTyping.lean#L161-L173)

The reader also asked whether duplication forces two paths inside one argument image to agree. [Projection](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeProjection.lean#L164-L232) only transports a common image while the variable is still bound. At a contraction the argument is inserted by the substitution lemma. The following rounds operate on ordinary syntax, with no requirement that the two copies reduce alike.

The final mathematical reading confirmed the selected-call argument, example and negative controls. It requested an explicit passage to finite chains. The [revised proof](../research/claims/C074.md) follows the reader’s second proposed route and [the checked induction](../formal/FrontierResearch/DelayedTreeChain.lean#L54-L71). Change the declaration by lookup at each link, compose the changes in the body assignment, then use the supplied argument just once. The raw projection and substitution inductions are explicit too.

## Independent attack and source check

A second reader tested the original marked-occurrence argument. The obstruction h ((λr:★.k) ★) → h k persists. A proposed alternative used a raw common reduct with head h. A join of that kind follows from confluence and gives no R typing of the new subject. We did not rely on it. The reader also suggested using the tree domain of a surviving call. The retained rule here supplies and transports a witness for that application. C030 alone does not project an arbitrary reduction of an expanded family onto this rule.

A third reader checked the definitions and the six Lean files, including the final split between syntax and projection. It confirmed the use of the ordinary map, the separate R witnesses, retained arguments, the two chain corollaries, exact scope of the five-node equivalences and the typed controls. Its warning about the missing audit at the time of inspection was addressed in the proof commit. The reader grouped two single-operation results together. For clarity, [substitute](../formal/FrontierResearch/DelayedTreeCall.lean#L54-L58) uses X ↠ Y and no lambda-free hypothesis. [bare](../formal/FrontierResearch/DelayedTreeCall.lean#L82-L86) derives that reduction using a lambda-free Y and conversion. Both require a permitted transformation A to Y.

**Limit.** The open-domain probe prevents cofinality. There are examples meeting both negative conditions of the restricted universal test in which the desired typing exists. No counterexample to historical EP has been verified.

## Checks

A clean local clone of [2633636](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/263363630f0d855b53bfc07058507c86417bae7e) passed on 14 December from 02:33 to 02:34 UTC. The formal tree was `468801d5c73d6601bcee158b35aa7c1ac74eb43d`. Lake reused its build cache. The kernel replay was fresh.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py
```

Lean 4.33.1 passed 2,190 exact axiom audits and fresh kernel replay of 349 local modules. All 60 new public theorems are in [the inventory](../formal/audit.json). Five use no axioms, one uses only propext and 51 use propext and Quot.sound. Three also use Classical.choice, namely restrict, universal and diagonal. The new substitution and context-change results do not require choice.

See [issue 105](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/105) for the integrated revision, independent CI and public readback. The finite probe E001 is separate from these proofs.
