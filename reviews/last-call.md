# Review of the dependent last application

14 December 2026 · [C101](../research/claims/C101.md) · [A127](../research/approaches/A127.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [LastCall.stop](../formal/FrontierResearch/LastCall.lean) uses ordinary typing in the generic context. The typed body cannot be a lambda by injectivity of product conversion and the generic no-product condition. All that is needed after substitution is the syntactic non-lambda fact. The instantiated result may have products and arbitrarily many redexes.
* [Track.project](../formal/FrontierResearch/LastCallTyping.lean) reduces the assignment while keeping the translated subject unchanged. At the dependent step the assignment B is normal before instantiation. After C031 gives a new body assignment below the original, confluence and normality of B justify reduction to B exactly. At later calls the non-lambda alternative allows an ordinary R application. At a fresh development one recomputes the [ordinary comparison](../formal/FrontierResearch/LastCallSpine.lean) by generation and ordinary subject reduction.
* The translation and raw substitution laws are those of C087. The [comparison with developments](../formal/FrontierResearch/LastCallDevelopment.lean) needs one of two facts at an actual contraction. Either the binder is never applied, or the translated argument cannot be a lambda by ordinary typing. This also supplies normality on normal input. The [cofinal proof](../formal/FrontierResearch/LastCallCofinal.lean) uses product cofinality twice and never assumes R subject reduction.
* [Admits](../formal/FrontierResearch/LastCallTelescope.lean) includes C090's Allowed directly. In the new alternative the fitting type is normal. Confluence reduces both compatible assignments to it. Under the mixed rules the full normal conclusion for a telescope recovers the original sort using normal retyping. A free newest position gives only some sorted reduct at source sort e. The C100 conclusions use the inner supply. In [C085](../formal/FrontierResearch/LastCallFinal.lean) only the normal-lambda alternative is strengthened.
* [Strictness](../formal/FrontierResearch/LastCallControl.lean) uses a closed identity, a genuinely dependent assignment and an additional application after the first product result. Earlier independent arrows cannot return the generic index zero. Ready fails by a raw input, as permitted in its definition. The [boundary](../formal/FrontierResearch/LastCallBoundary.lean) shows both failure of the enlarged test and failure of the non-lambda conclusion for the polymorphic identity. It supplies no negative typing result.

## Independent check

A read-only reviewer independently checked the two projections, context length, comparison with C087 and C090, inner supply conditions and the strict separation, finding no gap. A suggested extension follows earlier dependencies to a fixed variable as final head. The case of a bound variable as final head needs additional care, since its instance may be a product.

## Verification

Proof commit `f6dd073bc492377e12aaaff7118da2c6d774727d`, formal tree `b9595dd890c43cd4689fe3b84fcc21b49ffe9aa0`. Lean 4.33.1 with one worker passed the umbrella build and `python3.12 scripts/check_formal.py`. The checker audited 3,930 declarations and replayed 623 local modules in a fresh kernel. Among 72 new audits, 21 use no axioms, four use propext, 41 use propext and Quot.sound, and six also use Classical.choice. No proof holes or new axioms.

Registry, generated index and 38 infrastructure tests passed. The clean reproduction receipt is summarized on the issue.
