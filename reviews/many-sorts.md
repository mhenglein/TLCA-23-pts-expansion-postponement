# Review of the multivalued example

13 December 2026 · [C016](../research/claims/C016.md) · [Lean source at 3fbba95](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3fbba9535af37dcb7abec5bd84b4f0cad3bd4896/formal/FrontierResearch/ManySorts.lean)

## Integrator readback

The first author returned an incomplete file and released it. [A024](../research/approaches/A024.md) records the failed inference and the repair. The checked source has an actual R typing before and after erasing sorts. The variable at index one is the outer declaration. All the annotations and assigned types used to weaken the witnesses are closed. The negative part allows any context for the impossible ordinary sorting and any final reduction of the R assignment. It uses ordinary subject reduction, never subject reduction in R. Sorting 0 at both 0 and 1 is permitted, and sorting 1 at 0 is not. The rank check on both rules proves EP independently of restoration.

## Clean verification

[Combined formal revision fbe378b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fbe378bbc9d328662c66a0cd8811dfb86be2a792). The command `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with a separate output directory made a fresh source checkout. Python 3.12.5 ran 35 infrastructure tests. Lean 4.33.1 checked all 157 exact axiom sets and replayed the kernel proof. Both checks passed. There are no registered experiments. This covers [C015](../research/claims/C015.md) and C016 together. No runtime installation was tested.

## Independent check

A separate reader reviewed 3fbba9535af37dcb7abec5bd84b4f0cad3bd4896 against the exact quantifiers of Q013 and Collapse.Reflects. They checked both rule triples against C014, the two positive typings, the use of ordinary typing and reduction in the negative proof, the declaration lookup and the quantification over all preimages. They found no remaining objection. The system is neither functional nor total on product inputs, so the positive transfer statements of C015 stand. The reader did not run a duplicate build.
