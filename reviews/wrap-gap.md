# Independent readings of the argument test

13 December 2026 · [Issue 64](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/64) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/83bd34aae4874b26914c862b5b49ae70e2cb91d3) · [C044](../research/claims/C044.md)

## Scope

The result is an equivalence for [Q034](../research/questions/Q034.md) and a positive instance of [Q040](../research/questions/Q040.md). The [test](../formal/FrontierResearch/WrapSort.lean#L16-L21) in enlarged systems is still open. Both readers compared the original sheet with [the historical question](../research/problem.md). The printed display sorts the old type and reduces it to the new one. Historical EP needs the R sort of the new type and reduces that type to the old assignment.

## First mathematical reading

A fresh reader reconstructed the ordinary proof without opening Lean. They accepted the use of the fixed upper list by a lower f, the two contractions and inversion at h, strengthening, and the inert endpoints. They found no counterexample. They asked for explicit R-validity, the conversions in the same context, the scope of the finite-table step and a proof of reflection. The revised [§§3–5](../research/claims/C044.md#3-detecting-a-failed-list) supply these points.

One proposed change was to pass immediately to a finite supporting subtable before applying the parity argument in the enlarged specification. This risks changing the tight pair. The proof instead uses [excludeAt](../formal/FrontierResearch/LocalSign.lean#L18-L24), which takes bottomness at the indicated sort and has no finiteness premise. First exclude q. If there are no live old sorts also exclude o. Then choose a bottom live old sort using only the original finite rule list. No path from an old sort visits either fresh sort. The infinite family of new rules never enters the finite choice.

On a second reading the mathematical reader accepted this resolution and the reflection induction. They asked us to repeat the context validity in §3 and specify that each strict move reaches an old input sort. Both clarifications are in the text.

The reader reported 482 quiet tables on two labelled sorts. I independently enumerated the 16 subsets of the four ordered axiom pairs and the 256 subsets of the eight ordered rule triples. From each sort start at even parity, traverse with parity toggled only on domain edges, and record visited pairs of sort and parity. Reject if the odd copy of the starting sort and either copy of any active sort are reached. Of 4,096 tables, 482 passed. All 482 still passed after adjoining 2:3 and (0,2,2), (1,2,2), (3,2,2). This is a small check of the graph construction. The proof for arbitrary sets is [quiet](../formal/FrontierResearch/WrapTable.lean#L66-L84).

## Formal reading

A separate reader inspected the five Lean modules against the statement, previous definitions and the sheet. They checked the empty and continuation tests, unsorted displayed product, renaming, the recovery of a typing by inverting h and the extension argument. They initially suspected a missing conversion at [WrapSort lines 79–82](../formal/FrontierResearch/WrapSort.lean#L63-L83). On rereading the explicit type they withdrew this objection. The gap there is stated at the renamed representative X. The preceding step already changed the upper assignment to X. No Lean change was needed.

The reader confirmed that [detect](../formal/FrontierResearch/WrapTransfer.lean#L276-L305) needs both R sortings and only the initial lambda-free condition. The final test imposes both lambda-free conditions. We clarified that the nonempty-list argument in §4 is an alternative observation. Lean gets the product reduct from C042. The System F list [H] inhabits the test premises in System F itself. There is no assertion that this example alone inhabits the universal conclusion for every enlarged table. A genuine lambda argument and the failure of the one-sort diagonal extension are [separate controls](../formal/FrontierResearch/WrapTest.lean#L28-L76).

## Reproduction

Start in a clean checkout of `83bd34aae4874b26914c862b5b49ae70e2cb91d3` with Lean 4.33.1 installed.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/TLCA-23-wrap-gap"
```

Of the 31 new entries in the [audit inventory](../formal/audit.json), eight use no axioms. The diagonal control uses propext alone. Fifteen use propext and Quot.sound, including the transfer of failure. Seven also use Classical.choice, including the table equivalence.

On that clean revision all 35 infrastructure tests, the build, the 943 exact axiom comparisons and the first complete library replay passed. The legacy script then started another replay for each audited module. During that repeated work we paused the loop and ran a separate check in the same clean clone.

```sh
cd formal
LEAN_NUM_THREADS=1 lake env leanchecker --verbose --fresh FrontierResearch
```

**Fresh replay PASS.** The compiled import header included exactly the 136 project modules found by listing the Lean sources. All 141 formal input hashes other than the README matched the handoff. We then terminated only the redundant loop. The original reproduction receipt therefore records **FAIL** with exit −15 for the interrupted subprocess. It is not a passing end-to-end receipt. [Issue 69](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/69) tracks the replacement and [issue 66](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/66) tracks the combined clean run.
