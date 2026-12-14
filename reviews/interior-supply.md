# Review of permanent loss at the original slot

14 December 2026 · [A140](../research/approaches/A140.md) · [C114](../research/claims/C114.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

1. [Stage](../formal/FrontierResearch/InteriorSupplyStage.lean) uses the number of younger variables as the selected index. In the term before substitution all supplied values are variables. The stage at the full list equals copy by closedness. At the empty list it equals E. A stage step is a single Cut since both remaining abstractions and annotations are normal under variable substitution. Uniqueness is used for the unspecialized path only.
2. [Origin](../formal/FrontierResearch/InteriorSupplyOrigin.lean) transports the actual weakened slot by the ordinary map restricted to the older parameters and selected variable. Lifting commutes with the extra shift. Original has precisely ΠΔ.e as assignment. The surrounding products use codomains only. The C113 request and the new supply use one source position. There is no equality assertion for arbitrary witnesses of those two existential statements.
3. [The probe](../formal/FrontierResearch/InteriorSupply.lean) uses closure of both products. The assignment of the head with two older entries is reduced before the spine is inverted. Strengthening uses the actual reduction from the sorted copy instance. The reverse implication weakens a sorting of a reduct and reduces an assigned type. Neither direction uses R subject reduction.
4. [Prefix transport](../formal/FrontierResearch/InteriorSupplyTransport.lean) takes two hypotheses on the younger list, an ordinary exact map and an R supply at convertible assignments. Restriction of the full lookup yields both even when this list by itself need not be a valid telescope. At each application ordinary subject reduction and domain comparison expose a product and a common reduct of its domain with the next actual's assignment. No conversion between result codomains is inferred. Ordinary typing of the full application gives an R sort if the reduct has any R type. Isolation is used to get the specified e on the earlier side.
5. [Retention](../formal/FrontierResearch/InteriorSupplyRetained.lean) classifies any earlier reduct unreachable after immediate contraction. Inversion freezes the normal actual. The instantiated body reduction is available on the other side. Until that contraction no outer application can expose a lambda. Every surviving pair thus witnesses absence of an answer at the retained domain. A common reduct alone would not suffice for this inference.
6. [Frontier](../formal/FrontierResearch/InteriorSupplyFrontier.lean) includes arbitrary target length through the enclosing Detail. The proper slot and older image use the existing C097 indices theorem. The shorter Test omits the unspecialized declarations and the uniform assertion about survivors, keeping a single retained witness. Its converse uses only the redex typing and literal loss. This does not imply the existence of any failure.

## Independent review

Separate static review found no gap. It checked agreement of the selected index and original supply, the unrestricted assignments excluded at every prefix, and the use of common domains without functionality. It emphasized that a surviving earlier reduct need not give cofinality. It also suggested applying exact substitution to test the open body at assignments of the actual.

## Verification

Proof commit `a3a3227dd12e2d56850edc9e51fed243f7782269`, formal tree `057d26ddd78227582ffe5d78e0540464bdd5f2c8`. After correcting two minimized namespace headers, the single-worker umbrella build passed. Among 62 new theorem audits, 13 use no axioms, one uses propext, 37 use propext and Quot.sound and 11 additionally use Classical.choice.

Single-worker Lean 4.33.1 via `python3.12 scripts/check_formal.py` passed, including 5,011 audited declarations and fresh kernel replay of 833 modules.

Registry build and check passed. Python 3.12.4 passed all 38 infrastructure tests. Clean reproduction against the committed records is reported on issue 122.
