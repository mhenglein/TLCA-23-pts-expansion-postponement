# Review of the fixed identity test

14 December 2026 · [C092](../research/claims/C092.md) · [A118](../research/approaches/A118.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [C089](../research/claims/C089.md) is used at Seven with an arbitrary strict lower bound. In [sealAll](../formal/FrontierResearch/ClosedReturnSuffix.lean) the extended telescope is Δ ++ Z because the Lean lists start newest first. Sealing a local appends it to Δ. Reopening uses a variable at a reduced assignment. Neither an expansion nor general context conversion for R is assumed.
* The two systems supply [Rules](../formal/FrontierResearch/NormalTelescope.lean). The product wrapper ending in e only needs the (p,e,e) direction. The imported equivalences also use the other direction. [Closed](../formal/FrontierResearch/ClosedReturn.lean) asks for cofinality, stronger pointwise than the existence of one sorted reduct in C089. The converse in Ω⁺ proves the universal assertion. Only the ★ theorem is a same-system equivalence here.
* [C087](../research/claims/C087.md) enters through [C090](../research/claims/C090.md). Its exact one-development conclusion is used at the single supplied variable. The two applications of the normalization theorem require a normal domain and a normal assignment matching it, available by [Data](../formal/FrontierResearch/ClosedReturnExact.lean). [C091](../research/claims/C091.md) applies with the complete list of one declaration. Failure to have a normal representative does not imply loss of sorting.
* For the fixed test it is crucial to distinguish DʲM from an arbitrary reduct at the same distance. [revealSteps](../formal/FrontierResearch/ClosedReturnFixed.lean) uses normality of the arguments, and [escape](../formal/FrontierResearch/ClosedReturnRounds.lean) uses projection to a complete development. Only a reduct with no sorted descendants gives the persistent conclusion on that term.

## Independent review

A read-only reviewer checked the product join, context transport, telescope construction, identity application and timing, and both equivalences. The reviewer suggested checking C089's seven-node subject directly. That path now avoids C090 and C091 in the proof that the cofinality test suffices. The extra restrictions of LongSix still use both.

On follow-up the reviewer identified a real distinction. Sorting the iterated product at e need not sort the final body at e in Ω⁺. For example, with p the old distinguished sort, g:e → e and k:(e → e) → p give a final body of sort p. The proof now retains an explicit R typing of the body at e and normality and validity of the entire source telescope. Both are transported by reassociating the suffix in sealAll. The first version with the weaker input restriction was sufficient, but did not justify identifying its inputs with the stated source class.

## Checkpoint

Proof revision `cf756289721bc94335a1349ed747f4c83f72c59e`, formal tree `3f1b5172fd5ffb4195ef1764ae3d9012ac767a90`. Lean 4.33.1, one worker. The 71 new theorem audits use no axioms in seven cases, propext alone in four, propext and Quot.sound in 34, and those two plus Classical.choice in 26. No holes or additional axioms. No computational sample is used to establish either direction.

At that revision `python3.12 scripts/check_formal.py` passed 3,155 declaration audits and fresh kernel replay of 506 local modules. The documentation and registry update passed `python3.12 scripts/research.py check` and all 38 tests in `python3.12 scripts/check.py`. **EP is open.**
