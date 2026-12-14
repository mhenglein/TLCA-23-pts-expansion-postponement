# Review of finite unfolding and recursive substitution

14 December 2026 · [Proof note](../notes/2026-12-14-finite-unfolding.md) · [Source commit](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/cee061607fa3d3b8af137ca51ccc208f8564c09e) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Scope checked

* [Layer](../supplements/persistent-sorting/Unfold.lean#L39-L94) tests syntactic lambda visibility in just one direction. The development of the actual supply must reach the instance of the next open expression. Hiding a lambda or supplying only a path out of the original term can each invalidate the reduction. The two typed counterexamples test these distinct changes.
* [System.loss](../supplements/persistent-sorting/Unfold.lean#L193-L242) chooses a single path length k before n and Γ. For each later n the exclusion is conditional on a typed supply in that context. To get a sequence of genuine failed ordinary judgments, System.failures needs the initial R judgment and typed substitutions throughout. It uses ordinary subject reduction, never R subject reduction. A path with no further sorting at q excludes that q alone.
* [Returns.recursive](../supplements/persistent-sorting/UnfoldSimple.lean#L82-L143) allows a different simple type and a different body at every stage, in a fixed older context. It asks for an R-typed normal reduct of each open body at the previous parameter type. For the actual arguments, unboundedly many indices with some correctly typed reduct suffice. The result holds for the original choice of allowed sorts. The open subject need not be normal.
* [The application](../supplements/persistent-sorting/UnfoldStream.lean#L357-L533) uses the one-sort system. The chosen stage is an application even though it reaches a lambda. The four operands are reduced separately. Stage.next starts after one complete development. The raw path from Wᵢ is used by confluence. Recovery of T below Wᵢ is distinct from the direct proof of Wᵢ:T.
* The general factorization does not imply cofinal sorting of any of its open tests. In particular the parameter of [C092](../research/claims/C092.md) falls outside the simple type case. No counterexample to historical EP is established.

## Reproduction

Run from the root at `cee061607fa3d3b8af137ca51ccc208f8564c09e` with a new output directory.

```sh
bash supplements/persistent-sorting/replay-unfold.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-unfold --formal
```

* The separate replay passed in a fresh clone on arm64 macOS with Lean 4.33.1. It built 188 dependency jobs. The [audit](../supplements/persistent-sorting/UnfoldAudit.lean) traversed all declarations in LoopCofinal (151), Unfold (57), UnfoldSimple (30) and UnfoldStream (85). All 323 passed the allowlist of propext, Quot.sound and Classical.choice. The three new modules account for 172 declarations. The fresh kernel replay of UnfoldStream with its imports passed. The clone remained clean.

* The second command used a fresh checkout at the proof commit. The repository checks and 38 tests passed with Python 3.12.5. The central Lean check passed the inventory of 3,155 declarations and fresh kernel replay of 506 local modules. That inventory excludes the supplement, which is why the first command is needed. The sole scheduled experiment E001 ran with exit code zero and passed its controls. Its verdict remains UNKNOWN at the 5,000 limit per closure. The repository gate is PASS and the research status is INCONCLUSIVE.

SHA-256 of the new files in `supplements/persistent-sorting/` at the proof commit

```text
e2715028a857b22380f8dbaa42e29904051dd0161a9d87f877e9774a3b8d3809  Unfold.lean
24c3e31d004367d6968e0f12edbbff84d57ef5aba8f6b65249a7127afd66898b  UnfoldAudit.lean
f53f81b32595cfb69f3de81c330d96375e477c4ecf72e4e168ef37e3b66edd22  UnfoldSimple.lean
8c90091f427417633fd0083c316ba74d13691408fed2008e8fade953a7e31aa7  UnfoldStream.lean
157736f92aaf3fc759e9c073f9306bfab571130181adec7b402e85a24077d9b1  replay-unfold.sh
```

## Independent reading

Two internal readers separately checked the committed sources. One followed the quantifiers, substitution and reduction directions of the general results. The other reconstructed the example, including the shifted handler annotation and the strict size decrease for non-normalization. Neither identified a mathematical error. They did not run independent builds. The clean replays above were run separately.

The first reader noted that taking the identity as a constant supply and as its own open code would only repeat the original closed test. This is a valid instance of the factorization but gives no new positive proof of [C092](../research/claims/C092.md). The second reader confirmed that the cleaned handler needs only some R type. Exact T is recovered at the whole application, with no appeal to R reduction of the subject.
