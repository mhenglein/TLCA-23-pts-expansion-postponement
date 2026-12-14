# Readback of the fixed regularity test

14 December 2026 · [Proof note](../notes/2026-12-14-fixed-regularity.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/66ff724b8cec4b7cae43ffa180e0b398f469b88f) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Scope of the result

The [fixed judgment](../supplements/persistent-sorting/FixedRegularityFixed.lean#L17-L89) has only the context as a free input in each indicated specification. With index zero newest, it is

    (0 e) : 1 (λd:e. 3 e).

The index 3 is under d, so the variables are the three newest in the outer context. The [Fixed](../supplements/persistent-sorting/FixedRegularityFixed.lean#L51-L56) question needs no uniqueness assumption. The stronger restriction Only requires uniqueness and a late suffix. Missing is a separate existence statement about counterexamples. No test assumes that a failed example exists.

* The implication from EP uses ordinary sortability of an R application assignment. The converse builds a counterexample to the fixed test from a failure of [C068](../research/claims/C068.md). The original source of a universal failure need not be Ω. The ★ result is for ★ separately.
* [The change](../supplements/persistent-sorting/FixedRegularity.lean#L20-L159) is one contraction of a syntactic identity on a bound variable. Its argument has precisely the identity's domain. The **outer** argument g e can miss the annotation. The two applications do different work. One complete development contracts both redexes that were present. The one-step square by itself uses no typing.
* The unchanged normal body and its weakening in [the pair](../supplements/persistent-sorting/FixedRegularity.lean#L297-L429) have different indices. In the pair the codomain stays below a declared product, so every R assignment is a reduct of the same substituted body. The proof of necessity drops the fresh function by strengthening. It removes the checker across the dependent declaration by an exact substitution. Ordinary conversion in Site.ordinary is not part of the R derivation.
* [The growing sequence](../supplements/persistent-sorting/FixedRegularityFixed.lean#L91-L172) is indexed by natural numbers. At each pair, the first new declaration reduces to e → U. In the second, U is weakened past the first. The negative conclusion is about their normal forms **in the original respective prefixes**. The declarations before the indicated suffix need not normalize. No claim about a single infinite valid context is made.
* [The control](../supplements/persistent-sorting/FixedRegularityControl.lean#L73-L170) has the strict mismatch, normal assignment and arbitrarily long one-step suffixes. It satisfies the positive conclusion. The proof of the lower bound uses uniqueness of the assignment for the subject bound and ordinary regularity for the assignment bound. The sizes exclude contexts.

## Replay

From the repository root at `66ff724b8cec4b7cae43ffa180e0b398f469b88f`, using a fresh output directory, run

```sh
bash supplements/persistent-sorting/replay-change.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-reg --formal
```

The first command passed in a clean clone with Lean 4.33.1 on arm64 macOS. The build reported 142 dependency jobs. The [audit](../supplements/persistent-sorting/FixedRegularityAudit.lean) inspected all declarations in the three new proof modules, 144, 40 and 16 respectively. All 200 passed with only propext, Quot.sound and Classical.choice allowed. The fresh kernel replay of FixedRegularityControl and its imports passed. The clone remained clean.

SHA-256 for the new files under `supplements/persistent-sorting/`

```text
bf51ecfbe74a56aaa4b2885b16cfdae52555e08fd01698aab5e58b49b59e7256  FixedRegularity.lean
e730444b81ac1dd48d652040d6f2c1e0da8f4e15586fd169e9e672852fb3448e  FixedRegularityAudit.lean
1a251d0ecda06d298994c53624c95fb7be8925d1d5f688c811ba9491b5816d61  FixedRegularityControl.lean
672b6911d4356a6fa2294cc06acbcd71fe81bc8ab82b513a8d7eeee9c04292b3  FixedRegularityFixed.lean
6dec083687ac00fefc2f704982d12d35550019991aebece6bd3a4cefb5661330  replay-change.sh
```

The second command passed the repository gate in a separate fresh source tree. All 38 infrastructure tests passed. The central proof check audited 3,155 declarations and replayed 506 local modules. That check excludes this supplement, which has its own audit above. The E001 verdict remained UNKNOWN. The overall research status was INCONCLUSIVE.

Two independent read-only reviews of the proofs at `778c54d45e191e66dd6dfe76140325b18d42544c` found no remaining mathematical objection. They checked the direction of the type reductions, the use of ordinary typing, the residual of the inner contraction, the quantification over suffixes and the size bounds. Strict mismatch excludes the specified input type, and the directed change excludes reverse reduction. Neither condition excludes conversion. The final proof revision changed the module and namespace names from SingleChange to FixedRegularity to keep them separate from work on issue 122. Both replays above used the renamed revision.

These checks establish the reductions and controls. Historical EP remains open.
