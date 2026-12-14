# Review of the closed identity test

14 December 2026 · [Argument](../notes/2026-12-14-closed-world.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Final proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/15ea16505f9ab9895c3aa948b94191a2abc47a99)

## Source review

Two independent agents reviewed separate groups of modules. These were read-only source reviews. Each proof file remained unchanged after its review. The audit and replay list grew with the proof. No reviewer reported a logical defect.

* [WorldContext through WorldSingle](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b51a0ba7f6fb5ddd251d7d76f79a44cb269f2509). The first reviewer checked both directions of declaration transport, the order of concatenation, product formation and inversion, and the equivalence at one declaration. A second reader also checked the use of C109 for the closed loss. Lean uses newest-first lists. The statement on paper follows declaration order.
* [WorldSort through WorldPromotion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/2f73a775c4b147d44ac303f45df18a75d72d11e8). The first reviewer checked the direction of the maps under concatenation, the weakened lower input and the narrowed upper function. The observer's argument can be recovered from a typing at an unrelated assignment. Its domain is a reduct of the ending assignment. This step explicitly relies on the endpoint restriction. The implication at this revision starts with a hypothesis on all closed upper functions at K.
* [WorldEnv through WorldCriterion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/56d895feeb3cad1ff08aa185d6160073fd4ecec5). The second reviewer checked every constructor of the enriched derivation and the import of ordinary derivations by enrich. The explicit domain induction supplies goodness in the application case. This is where upper membership must imply lower membership. Applying the result at the empty substitution closes the reverse implication via the C109 loss. For necessity ordinary subject reduction suffices. The universal statement is parametrized by one universe level. The one-sort theorem uses the concrete ★ system.
* [WorldPoint through WorldWitness](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/15ea16505f9ab9895c3aa948b94191a2abc47a99). The second reviewer checked the exact closed node and the intermediate pool. H and K cannot be convertible. An entry at K takes at most one argument. Adding the closed identity supplies the explicit failed list. Conversely collapse precludes a change of verdict. The reviewer checked the lower test for all worlds, the exact binder recovered by matchBinder and the separate failure at every assignment below a later request.

I rechecked the mixed rules, the quantifier over reduced declarations, arbitrary recovered assignments, the use of an R-sorted reduct of the observer domain and the need for the changed graph. The original unrestricted C033 relation is not identified with the relation in this supplement. The test still needs a proof of success for every admitted closed function or an actual failing example.

## Reproduction

Use revision `15ea16505f9ab9895c3aa948b94191a2abc47a99` on [the public base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d1704d39da52a4e20bf44ffcd5f4c02a5a76221a), the pinned Lean toolchain and Python 3.12. Choose a fresh output directory.

```sh
bash supplements/closed-world/replay-closed-world.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-world --formal
```

A clean GitHub clone on arm64 macOS passed with Lean 4.33.1. Lake completed 478 jobs. [WorldAudit](../supplements/closed-world/WorldAudit.lean) checked 227 declarations, permitting only propext, Quot.sound and Classical.choice. It also printed the axiom sets of 146 named theorems. WorldWitness and its imports passed fresh kernel replay. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| WorldContext | 29 |
| WorldAppend | 9 |
| WorldProduct | 10 |
| WorldSingle | 8 |
| WorldSort | 12 |
| WorldTests | 33 |
| WorldBinder | 6 |
| WorldSeal | 16 |
| WorldCall | 6 |
| WorldPath | 16 |
| WorldObserve | 5 |
| WorldPromotion | 3 |
| WorldEnv | 20 |
| WorldFundamental | 4 |
| WorldCriterion | 8 |
| WorldPoint | 9 |
| WorldGraph | 15 |
| WorldWitness | 18 |

The separate central reproduction passed 38 tests on Python 3.12.5, audited 4,641 declarations and freshly replayed 757 modules. The central check excludes the supplement. E001 returned UNKNOWN and the overall research verdict stayed INCONCLUSIVE. These checks use already installed runtimes.

SHA-256 under `supplements/closed-world/`

```text
ab1dd4f91493ac5732e0e79c596ad0badae43eff19d08520078369d0e04976be  WorldAppend.lean
f214f93a6e5ef6a9c260a5c162a80ce81715483c490db50ff35c0031b5308fbc  WorldAudit.lean
cd38fd6f454ff271c5ae8cbb7df2db4aa7c8702f4f4d50747cb3736de1f28a38  WorldBinder.lean
8cd8d4ffbf252a02493460e6d61781e1287f4b0bce64506eb91d3f09e02ae7bf  WorldCall.lean
db3e95b685bd7c4e38c8cb20a0501b8ffd549af648ca5b79d6eb07750a7795ac  WorldContext.lean
85814d278d4ab4d90ca74b33c8764a9c863362407285e3aa4c655d5aedceb46a  WorldCriterion.lean
9edfee92a9eb82f4685908b9eae94413442286ba7fca1425f1d816f45272b8c0  WorldEnv.lean
5f36f0642770dc30b18be11238067887e330fb533e70fa0a2a9fb900e26ac8a6  WorldFundamental.lean
cb2f34081f1c57bd350ce7a4f2ae1fb98abc387ec7c7a2b66c2e19c95dc81cb6  WorldGraph.lean
4908bc31a3eb1bc32dc4a02f93837cfc363b2acf55e3659daf18ac69c150f2a0  WorldObserve.lean
46b6cf5735d9bd25549fe7ab3a83df95099b14ffad20ab5c3165f7d9e7693c3f  WorldPath.lean
da95963e0804aec0ee95e34887a316734ad80e66ba0875d30fb2638e00955f6a  WorldPoint.lean
3f6d5729d0c41d0c36afe085ece3fde9680b91c08eb6d1466541bb58a17b753b  WorldProduct.lean
7db254f1a6f3526e61ea1cd0d2c766a6c276e4f6d3526521d95eb2cedfcf59e8  WorldPromotion.lean
08037a877db5b960e47b2ae8a0fd34a528d7942cd1e4754ba34ff42d2c2340a0  WorldSeal.lean
7bfc7e73cbda0aac79a0ea353da7f801ef18c0e622784f32b7c2d1bb4f362684  WorldSingle.lean
7f86da8f9dcba5c1551b1c489748d9741b377183fa2761671f474252ca3e3835  WorldSort.lean
b43f5e12f578bf13c2ee7c1b69b9de37531a10a22c4fac5cad25105adfb607dd  WorldTests.lean
bce5f5b4f2005c3bd720ea7b03a00b73af233cb57d773b9fcd620848a0cb1cb4  WorldWitness.lean
5d614baf1fcfa31a0ecb68bd7a9b53f83a11b0f8a19ef8cae8c7d6508ba3217c  replay-closed-world.sh
```
