# Review of the finite observer exclusion

14 December 2026 · [Proof and limits](../notes/2026-12-14-dependent-packets.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/340c71c08c658ad33ae70333b466d35cd0dd57b1) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two agents independently checked separate parts of the proof at `340c71c08c658ad33ae70333b466d35cd0dd57b1`. They reported no defect in the statements as scoped here.

* The first checked [the two-index contradiction](../supplements/persistent-sorting/PacketLoop.lean#L148-L177) and [the bound using the finite context](../supplements/persistent-sorting/PacketVisits.lean#L193-L316). One fixed observer has at most one successful index for the exact frame. Switching observers does not evade the more general bound if they all come from a fixed finite list. There is no bound on how many head steps a visit can take. The hypotheses include ordinary typing of each observer in one variable and syntactic recovery of that variable. The proof does not cover arbitrary changing observers or different forms of observation.
* The second checked [transport to open inputs](../supplements/persistent-sorting/PacketOpen.lean#L49-L92), [the actual stage typings](../supplements/persistent-sorting/PacketTypes.lean#L167-L238) and [both controls](../supplements/persistent-sorting/PacketControl.lean). The transport requires both product exposure and a failure to recover any R-typable product. The stage typings allow arbitrary contexts, carriers and operators with the stated R typings in the fixed one-sort system Delay.P. The proof that lazy repacking has no ordinary type also uses that system. The strict construction does type, but lacks product exposure. A divergent computation by itself supplies no counterexample.

The distinction between the open transfer and the actual stages matters. The first is conditional in an arbitrary specification. The second discharges the stream typing hypothesis in ★. The notes separate these results.

## Reproduction

From a clean checkout of the proof revision, use a fresh output directory.

```sh
bash supplements/persistent-sorting/replay-packet.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-packet --formal
```

The first command passed in a clean clone with Lean 4.33.1 on arm64 macOS. Lake reported 164 dependency jobs. The [audit](../supplements/persistent-sorting/PacketAudit.lean) checked 319 declarations across Packet (96), PacketLoop (60), PacketVisits (40), PacketOpen (12), PacketTypes (47) and PacketControl (64). It permitted only propext, Quot.sound and Classical.choice. Fresh kernel replay of PacketControl and its imports passed. The checkout remained clean.

The second command passed the repository gates in a separate fresh tree with Python 3.12.5. It ran 38 infrastructure tests, audited 3,155 central declarations and replayed 506 local modules. The central check does not cover the supplement, so both commands matter. E001 returned UNKNOWN. The research verdict remained INCONCLUSIVE.

SHA-256 under `supplements/persistent-sorting/`

```text
f7e22700731c8392005afd893934ce5b0f4e715a641ece3dd81a3575f0c9e678  Packet.lean
93773259a5548507f38c288d64bdebf312624316b95353c40b2490352db07444  PacketAudit.lean
fa88e4bd6d29b4e5dabccbd485a850ff5b553c1fdf54755319e808e36137ea7b  PacketControl.lean
db8873ad315e478728bfbaa043dab12e2b734c9749cb3e285204a9af406b51ae  PacketLoop.lean
df74b0eff44c717d6d610f68698228715626b73f4784a3babdb1549c257318ca  PacketOpen.lean
c7fdd4181bdfddb40821193eca4b4323f9b3edef86c89b1c84dd1a47603ed9da  PacketTypes.lean
50e7f56b2ed210ceaafacf892333d8620e4882d0dca2b74c6086865165bd9b8c  PacketVisits.lean
ff054ae162294b0fdf21627f3e69225f5311df1ac138a127efc81c937107e661  replay-packet.sh
```

These checks do not prove EP or give an instance of its failure.
