# Review of argument sequences and product ranks

13 December 2026 · [C014](../research/claims/C014.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/73198f019442a93b72eea02f05c27c93fcd8d3f3)

## Independent challenge and sources

The outline reviewer objected to using a canonical rank. With three axioms p:p, p:q, p:r and rules (p,p,q), (p,p,r), even Πx:p.p has two distinct nonconvertible sorts. The objection rules out uniqueness. The proof uses Cover, which requires just one sorted representative. The lower lemma reuses the earlier stage if it is cheaper, or restricts the list test to a smaller stage. The step lemma inverts the join at the particular sort witnessing Cover. It does not use the sort assigned in the chosen spine. Control.higherOrder includes Πw:0.0 at the two distinct sorts 1 and 3. This directly checks the source of the objection.

The same reviewer identified Sokolov and Kuklev's PTS-rk. We checked the formula in the original preprint and separated its normalization result from this EP theorem. See [the source notes](../sources/README.md#product-ranks-and-normal-types). The reviewer's description of a related level result mentioned functionality. For jiamo's level theorem this applies to a separate syntax-directed result. We retained the narrower account supported by the declaration for EP. Earlier work such as Song's complete paper remains unverified. No claim of novelty.

## Independent formal review

A second reader checked both directions of Spines.criterion, Functions.criterion, the actual historical rule, the two binder substitutions, the empty argument list, rank lowering, both examples and the boundary cases against the specification at 3dd971f. They reported a pass with no direction error, hidden uniqueness assumption or missing sort premise. The bare-sort case needs no cover. They confirmed that rankedEP genuinely goes beyond disjointness and that escape only refutes the bound. They suggested stating the context order explicitly. The formal guide now explains how the mathematical order and Lean list representation correspond.

## Integrator checks

The lists in Spine.cons are ordinary dependent applications, with an explicit sorting of the chosen product. A final type convertible to the list output need not be sorted. The proof moves the request property across conversion after using ordinary subject reduction and EP in the necessity direction. Future preserves ordinary and R judgments separately. The proof constructs the required weakening maps from a sorted declaration. In the reduced binder case only the ordinary judgment converts back. The R proof stays at the reduced domain and Safe changes its target by convertibility.

The model construction uses no equation between the sort chosen in a spine and the sort witnessing the initial cover. It uses confluence to recover a product at the latter sort. The assigned next argument can then be converted to the joined domain in ordinary typing. The weak inequality retains the upper bound for the instantiated codomain. The strict inequality is required once per argument when restricting its stage. In Control.escape both the whole call and intermediate result have R proofs. The missing cover is about the intermediate result's type. It is not a failure of EP.

## Clean verification

PASS on a clean checkout of 73198f019442a93b72eea02f05c27c93fcd8d3f3. Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output <fresh-directory>` with Python 3.12.5 and Lean 4.33.1 on macOS arm64. All 35 infrastructure tests, 124 exact axiom audits and fresh kernel replay passed. No registered experiments. Of the 22 new public theorems, seven are axiom-free and fifteen use exactly propext and Quot.sound. [Inventory](../formal/README.md#application-sequences-and-product-ranks). The proof source reviewed at 3dd971f is unchanged at the audit commit.
