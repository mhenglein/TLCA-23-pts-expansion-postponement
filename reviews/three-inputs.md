# Review of the identity arity and fixed endpoint tests

14 December 2026 · [A142](../research/approaches/A142.md) · [C116](../research/claims/C116.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

1. The C089 actuals may have merely convertible assignments. The typing of the open function f uses Supply.up and Supply.use at the closed product ΠZ.e. All supplied terms are normal. Their weakened copies appear in argument positions of a neutral spine, so f and the entire package q are normal. All the other inputs of the fixed identity call are closed constants.
2. The direct product is C107's normal J. The new head declaration in Via is a closed normal product. After supplying P, R₀ and q the returned product is still normal, since the substitutions only place them as arguments or inside the independent arrow. The final application has I as its literal lambda argument. Both returns have R sort e before reducing. They reach weakened seven by weak head steps. The C085 endpoint loss uses strengthening, and cofinality concerns the applied product.
3. Under x:H the first argument gives an assignment below A → A by inversion at the normal H. Joining the domain reduction and codomain reduction recovers the second input at an assignment below the result. One more application keeps a literal sort exactly. The last inputs must be independent of x for strengthening. For a lambda f the normal annotation forces its exact application domain. Inversion, exact instantiation and assignment reduction then retain the sort. Confluence identifies normal endpoints. The lower bound is about this spine shape only.
4. The one-step construction now uses a variable argument for a different redex. Under g:W the argument I is fixed and the call g I can have only the weakened original seven as assignment. The unique assignment has no R type in a failure. This forces failure at the unused binder and at the checker. The only contraction needed to reach the checker is a root beta step. The annotation H → U can reduce. The common product used for g I is not assumed R-sorted.
5. Each implication from EP uses ordinary subject reduction and the exact sort conclusion of the historical rule. Conversely the construction uses an arbitrary lower bound and simultaneously supplies all three instances from one seed. These are conditional failures. No case in the three-case criterion is claimed impossible.

## Independent review

Separate read-only review found no substantive gap and confirmed the two designated systems and the lower-bound quantifiers. It emphasized the scope of the arity result, the possibly open normal predicate, and the difference between a losing normal endpoint of a sorted raw return and a root step on another redex.

## Verification

Proof commit `20cba8186527d4a6e26567a42345646a85db0a7d`, formal tree `3417d2757356ff5aca2fb3db02d7db2bc06630b7`. Single-worker umbrella build passed. Of 61 new theorem audits, 12 use no axioms, 42 use propext and Quot.sound and 7 additionally use Classical.choice.

Lean 4.33.1 via `python3.12 scripts/check_formal.py` passed with 5,130 audited declarations and fresh kernel replay of 860 local modules. Registry build and check and all 38 Python 3.12.4 infrastructure tests passed. Clean reproduction of the committed records is reported on issue 122.
