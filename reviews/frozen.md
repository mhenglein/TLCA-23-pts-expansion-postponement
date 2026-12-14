# Review of the comparison with fixed ambient variables

14 December 2026 · [Note](../notes/2026-12-14-frozen.md) · [Issue 129](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/129) · [Checked proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/65721d80a3f810d0486f03ef50ddfcfac1409ec1)

## What the theorems say

A second reader checked the closed declarations and the sequence with the final inversion lemma treated as a premise. I then checked the completed inversion proof and the two equivalences in the combined replay. Only the two declarations are closed. The ambient context contains f and can contain the free variables of M,w. In the source the actual position is a variable at index 2. The lambda used on a later link is its image under the selected substitution.

* The index equation in Shift fixes every variable of G under insertion or removal of local binders. Composition preserves the equation. In the carry argument, changes of local declarations need only an ordinary map. The R proof at the new declaration is supplied separately.
* An independent reader checked the challenge, substitution, projection and iteration modules. The invariant is the original suffix G. [Link](../supplements/return-site/FrozenChain.lean) can append intervening binders to the next source. Describing this as equality of all successive typing contexts would be false.
* The first control protects X,z. The second control places X,z above G, making substitution at those variables legal. The sort isolation assumption on the positive control is explicit. Neither control rules out all ways to choose the next comparison.
* In the new example [onlyFirst](../supplements/return-site/FrozenStart.lean) rules out a different first site after any preliminary reductions of P₀. The initial variable has just the assignment P₁. The theorem does not constrain unrelated instances at the next source. The displayed sequence in [build](../supplements/return-site/FrozenCase.lean) has a constant tail by construction.
* The negative inference in [rigidLoss](../supplements/return-site/FrozenActual.lean) permits arbitrary reductions of the two arguments, both assigned products and the final type. The intermediate assignment need not itself be sorted. It suffices that any typing of a reduct of the entire lambda forces a sorted assignment of a reduct of its body.
* [The converse](../supplements/return-site/FrozenCase.lean) needs no rank argument. Subject reduction in D gives a typing of the literal contractum. EP would give an R typing, contradicting the much stronger permanent loss. The forward implication uses a new call built from a hypothetical witness.

## Combined check

The supplement tree at `65721d80a3f810d0486f03ef50ddfcfac1409ec1` is `3b9ac3e5d421d679ecec84adc3701df048ac8a73`. From a clean checkout run the following with an unused receipt destination.

```sh
LEAN_NUM_THREADS=1 bash supplements/return-site/replay-frozen.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-return-final
```

On arm64 macOS with Lean 4.33.1 the first command passed in 76.79 seconds in a fresh GitHub clone. For this run the compiled central dependencies were copied from a clean build at [a67ca5c0](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a67ca5c09f32ca2db07ba9f92010fe2cd89b7d47) after verifying equality of the entire formal tree `4430411dfc3172d297c646c33bbe3f750209b8f8`. Lake checked the two targets, reporting 574 jobs. The script clears the inherited LEAN_PATH and builds every supplement file in a new temporary directory. No supplement object file was reused. [ReturnAudit](return-site.md) and [FrozenAudit](../supplements/return-site/FrozenAudit.lean) checked 272 declarations in 26 modules. Only propext, Quot.sound and Classical.choice were allowed. The latter printed 91 theorem reports. `leanchecker --fresh -v FrozenFinal` replayed the complete import closure in a fresh Lean environment. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| FrozenChallenge | 39 |
| FrozenCod | 7 |
| FrozenSupply | 12 |
| FrozenArrow | 6 |
| FrozenSwitch | 7 |
| FrozenMark | 34 |
| FrozenProject | 13 |
| FrozenEnv | 22 |
| FrozenCarry | 5 |
| FrozenChain | 6 |
| FrozenLocal | 7 |
| FrozenRepeat | 4 |
| FrozenPack | 11 |
| FrozenStart | 6 |
| FrozenCase | 3 |
| FrozenActual | 2 |
| FrozenFinal | 4 |

The second command used Python 3.12.5 in a clean checkout of the same commit. Infrastructure and the gate passed. It recorded 1,702 source hashes. The default E001 experiment returned UNKNOWN and the experiment status was INCONCLUSIVE. This run omitted the central formal check. The full central run with `--formal` had passed separately at [a67ca5c0](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a67ca5c09f32ca2db07ba9f92010fe2cd89b7d47) with the same formal and scripts trees. It passed 38 infrastructure tests, audited 5,011 declarations and freshly replayed 833 local modules. Central checks exclude supplements.

## Timing check

To isolate the compilation change, I used the same 24 inputs on both paths, through FrozenStart including ReturnAudit. Each run used a new empty supplement output directory and the same warm central build. I timed the build, these compilations and the first audit with `/usr/bin/time -p` and one Lean thread per process. These samples exclude the last three proof modules, FrozenAudit and the final kernel replay.

| Run order | Sequential | Two independent groups |
| --- | ---: | ---: |
| Sequential first | 23.70 s | 11.42 s |
| Concurrent first | 16.20 s | 10.32 s |

Machine load varied. These figures describe this part of the check only. Sharing a single Lake environment across four files gave no improvement in a separate short test. The [replay script](../supplements/return-site/replay-frozen.sh) overlaps independent imports, joins both groups before each dependency and replays the closure once. As negative controls I removed FrozenChallenge, ReturnPack, ReturnBridge and FrozenArrow one at a time in an isolated copy. Each run exited nonzero naming its missing input. All four runs cleaned up their temporary directories.

SHA-256 under `supplements/return-site/`

```text
d9c5f80843654abbf880576b54cefca02aef140771f7da5e78c4988c5ae15157  FrozenActual.lean
ca150cfc19dc4bdec1dcfee9bd70b9e49507886bd8301e31a4b940f856d0653e  FrozenArrow.lean
96d5842b6f33374c1de6eb91e24076248a3a7a76f7a0376a4ef1be6af2c8437e  FrozenAudit.lean
ae2ea5537292b53cc6c6e5c22c8915f2292dbe3394c7a28e98b30ca315359c56  FrozenCarry.lean
e929b35386bcea4b6f0d8208bc88e7040d11cb267973203b5b5514b5cd71fcb3  FrozenCase.lean
cfafee9c74bba76ec0827ce7c2e775a5542bdd5332245a439ad9d02de8976b74  FrozenChain.lean
f95ab3deddc20aafc32bd41c912c9b74361dedc068188f10d192c61b67163d0c  FrozenChallenge.lean
abb9d49afd2ee4b4dfd04752bf9228be2de81e1c0e4d8be925f7db1a7cd71c8d  FrozenCod.lean
c04762c3758edc7bea76a39384f9aec3fb7f35c206b497aefb62c512988c69d5  FrozenEnv.lean
5d8a4cab395b585eb3020e10bf13bb0fc44b23d00fba53bc005466f91c018e61  FrozenFinal.lean
3a36b987e4bfdd58f221d357942c1f075fb1afe03f348aa35b75e2a7b105d6e7  FrozenLocal.lean
fae3bbecd7deb77555b20ddd0cd42f1b31a1e112fb91987345d402eed4ef35e6  FrozenMark.lean
c740ce4243f5a2c55e2b1d123b6f946b6c2bbca208b9333b536d426a3e7a8baa  FrozenPack.lean
d1d58df22edaa910c8603f583194561a005065bd9123b2dec615e2eb302dad2a  FrozenProject.lean
5e33bc5cb4a501df14d5e1f3ae7bb41d8955f8072981b79dfeb3b332322d8e55  FrozenRepeat.lean
a8ac698862f8da4a12cdd9753cf90b53db8921fc2c457325d69d017c33fac2f6  FrozenStart.lean
2ae74a634006b702ce7e3b7c775015a083a4f4de7a589e64cd1f7aabed04fed3  FrozenSupply.lean
bb6908f69a824909b360e09f58bb99b458d26caf592e45b2298821289f66ddf9  FrozenSwitch.lean
48f797a1a42d763c3f0b2ad23578fca9cf492766ea6e8e6cdb9ffe4b461a0cee  replay-frozen.sh
```
