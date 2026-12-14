# Review of the fixed erasing call

14 December 2026 · [Proof note](../notes/2026-12-14-sort-marker.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Checked tree](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af70001e3dad5dccf032517e432116947caf7bd1)

## Independent checks

Two independent readers reviewed the proof sources read-only. I checked the mathematical interpretation against C064 and the historical direction in [the problem statement](../research/problem.md), ran the builds, and compared the remote files. Neither reader reported a material proof defect.

* [First review](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6997ccc956b11a497a0b1635a9a396f7ec2b5d09). The first reader checked reflection of a clean subject and an arbitrary reduct, both head steps, ordinary conversion for the requested typing and the recovery of a product before the first application's assignment reductions. In particular the domain of the product at that stage need only reduce to the final domain. The kind argument excludes the old sort case. The reader also checked both directions through C064, including the small-universe test. The test on arbitrary two-step terms imposes no typing on the intermediate expression.
* [Second review](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af70001e3dad5dccf032517e432116947caf7bd1). The second reader checked the generalization of MarkerSystem used for the last three files. The extra product rule cannot survive reflection, since it requires the fresh body sort. The reader checked that readShell extracts a sorting of the actual annotation and a rule with second input b. On the embedded probe the inactive axiom target q cannot sort an application. The rule table then forces b. Both immediate reducts used in the stronger criterion have both R typings. All judgments in this test use the empty context.

The proof bounds two particular head computations. It gives no normalization assumption on all subterms and no assertion that every immediate reduct works. It transfers the problem to an implication about typings of the same written term. The implication itself remains open.

## Reproduction

Use revision `af70001e3dad5dccf032517e432116947caf7bd1` on [the public base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d1704d39da52a4e20bf44ffcd5f4c02a5a76221a) with the pinned Lean toolchain, Python 3.12 and a fresh output path.

```sh
bash supplements/sort-marker/replay-sort-marker.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-marker --formal
```

The first command passed in a clean GitHub clone on arm64 macOS with Lean 4.33.1 and 253 Lake jobs. It also compiled PersistentSorting from this checkout. [MarkerAudit](../supplements/sort-marker/MarkerAudit.lean) inspected all 115 declarations in the eight new proof modules, allowing only propext, Quot.sound and Classical.choice. It printed dependencies for 65 named results. Fresh kernel replay of MarkerCorners passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| MarkerSystem | 28 |
| MarkerCall | 20 |
| MarkerRead | 5 |
| MarkerExact | 6 |
| MarkerCriterion | 12 |
| MarkerShell | 27 |
| MarkerOne | 8 |
| MarkerCorners | 9 |

The separate central reproduction passed 38 tests on Python 3.12.5, audited 4,641 declarations and freshly replayed 757 local modules. This excludes the supplement. E001 returned UNKNOWN and the central research result stayed INCONCLUSIVE. Both checks used installed runtimes.

SHA-256 under `supplements/sort-marker/`

```text
76ce9a6b9f8181f10c600a8108061f75c1a565060ca564e39bdc0563e5248913  MarkerAudit.lean
768347edcc4103c55e95aed43d4cbe19f6ce1859d4c599b51c575ffe6bba1738  MarkerCall.lean
0710279339c32e70e08b561002defc12aabcbd77b826dd09ecca2697d0149916  MarkerCorners.lean
45f75b1531941529668a134ebb25f7854e1994f2c76e5d6e7574934b6546ba96  MarkerCriterion.lean
2efec1dd8fcab34418ed73c07a863cd092614c12c6a80fa368fea0e8490d46f1  MarkerExact.lean
de61de3af590fd1b78bb99aad8462b82caa26a10a36250ce8d33cd24c2348972  MarkerOne.lean
08de07991d5b75d400c7a469ad751edfe8654b27384bb5a054837e1e905ce727  MarkerRead.lean
e3e632b4d303e9d4fff6eddadde77cec3a9126cee1022c7e5ffa09b7f117a5ec  MarkerShell.lean
4b0c3efad782c5f86827dad3e37e216addb2af2a80c8a936afd5928f8fa076e9  MarkerSystem.lean
415c3c7d513a8cdd8c16e4b56c9384db50e88ba1184bf18d6ae65d83ff3de8aa  replay-sort-marker.sh
```
