# Review of the return to the same declaration

14 December 2026 · [Note](../notes/2026-12-14-return-site.md) · [Issue 130](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/130) · [Checked proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/65721d80a3f810d0486f03ef50ddfcfac1409ec1)

## Scope of the check

Independent source reviews covered the identity construction, the variable-headed lift and the three-variable endomorphism. The reviewers found no circular use of EP. The positive R typing, ordinary test map and conditional non-answer were checked separately.

* Read the [definition of Edge](../formal/FrontierResearch/DomainDescentEdge.lean) and its embedded Switch and Failure. A returning instance needs one ordinary map on the source, an R-sorted annotation, an R-typed actual and lack of any answer to the annotation. Merely reproducing the source would be insufficient. Both examples give these conditions under the stated hypothesis of failure.
* The first source includes the two binders inside the guard. Comparing the source with the position alone, before appending the context X,z, would give the wrong equality. The unique-step proof is for a fixed switch input. No uniqueness of a typing derivation or of an outgoing edge in general is implied.
* There is a real difference between the ordinary substitution and the R typing at the reduct. In [the second example](../supplements/return-site/ReturnDemand.lean), the test function uses an annotation U which lacks any typable reduct. It is given an ordinary typing. Typing it in R would beg the question. The positive side contracts under the outer binder. The negative side considers both retention and contraction of the inner head.
* In [the added declaration](../supplements/return-site/ReturnLift.lean) inversion at the head variable includes **all** reducts of its product type. Every possible result stays below the unsortable specialization even if the argument has also reduced. The strengthening step drops an unused variable from a shifted subject.
* The implications from a self-edge to failure use [C112](../research/claims/C112.md). The reverse implications start with a [C114](../research/claims/C114.md) witness. No theorem constructs such a witness unconditionally. This distinction also applies in the one-sort system.

## Reproduction

At `65721d80a3f810d0486f03ef50ddfcfac1409ec1` use Lean 4.33.1 and Python 3.12. The combined command builds both sets of modules and runs both audits. For the first nine modules alone use [the smaller replay](../supplements/return-site/replay-return-site.sh).

```sh
LEAN_NUM_THREADS=1 bash supplements/return-site/replay-frozen.sh
python3.12 scripts/reproduce.py --output ../receipt-return-final
```

The clean GitHub clone passed the combined check. [ReturnAudit](../supplements/return-site/ReturnAudit.lean) checked every one of the 84 declarations and printed dependencies for 47 named theorems. The allowlist is propext, Quot.sound and Classical.choice. The fresh kernel replay of FrozenFinal includes ReturnRoot, through FrozenCase. See the [combined receipt](frozen.md) for the exact cache boundary, timings and central checks.

| Module | Declarations |
| --- | ---: |
| ReturnPack | 5 |
| ReturnDemand | 5 |
| ReturnIdentity | 16 |
| ReturnMap | 17 |
| ReturnOnly | 5 |
| ReturnLift | 1 |
| ReturnBridge | 8 |
| ReturnEdge | 23 |
| ReturnRoot | 4 |

SHA-256 under `supplements/return-site/`

```text
f508ee7dfa2f9875f4ba25d504fa014b7f07c284cee8a45be61810be5e995ec4  ReturnAudit.lean
ad49cef82cf4b04cc98a1c579842721a00dc816f06befd4ebedaa123a102fef8  ReturnBridge.lean
ea724395ebb9fa110f6a75201515bb216561b928367aad3fbe9dd939b2b9e7fa  ReturnDemand.lean
5c6a3cf4493674f845fb2c79262ffad8c1218dcada12cc3fe41183fc977956b3  ReturnEdge.lean
0797d7d3f0cda6bd01e915840f9232ed9e1e4b01786ff4ececa9bf0fc13c2572  ReturnIdentity.lean
46e2d7f21011489ae9dd504047fd3a58b0eed9755d069c8a71fc821fabc8ef8c  ReturnLift.lean
ee11dbd42525bb1a8257d9223832223afd2e7a7a1138a4f5e07da215c0dee8c8  ReturnMap.lean
d2d4dcef31e145ebe500d2ed33b43a04df25bd922329303316e423ff49b031f8  ReturnOnly.lean
2959392e9a93749af6590b3e7658577bf43d7ffe7cb287f47b6a0ed55dc68cf0  ReturnPack.lean
04f5e8831d5fd6ab827bc8c3f6cbd2e75c99fb57a867a7b2cf3d79f9817b2ad0  ReturnRoot.lean
b94478d6538bb0874b95c973232d46c24d01c8a36220ad4afc6b1db373b39f1d  replay-return-site.sh
```
