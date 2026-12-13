# Review of the test for a change of sort

13 December 2026 · [issue 38](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/38) · [checked revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/eac2af7cbcbc7a261e089e1aabec004d46903998) over 0ed8f98 · [C026](../research/claims/C026.md)

## Integrator readback

Joint includes every diagonal pair. The proof uses it only as an upper bound. A product pair requires two joint premises. A path extends through one premise while retaining the other joint pair. Its source is directed. If an application has sort p the axiom out of p must use the second input of a product rule. Its reduct may have another sort with no outgoing axiom. The sort obtained by the application need not be the result sort of that rule.

The induction in trace is on the original syntax, including the dependent codomain. The identity substitution in restore goes from a derivation with the reduced domain to a derivation under the original one. The subject reduction used at the join is ordinary. For a missed R typing the other endpoint requires only D. There is no claim that every formally admitted path is realized. In particular the obstruction theorem retains an actual failing application at its start and only asks for the later pairs in the signature.

The example contains an R proof of both sorts of 2. Sort 1 has no outgoing axiom, yet the proof at the reduced term uses it. The missing rule (3,3,u) cannot be reached from the actual change (0,1). The separate negative control uses C016, which independently establishes EP and failure of reflection.

## Verification

From clean eac2af7cbcbc7a261e089e1aabec004d46903998 ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with dedicated scratch and output directories. On macOS 15.7.9 arm64 with Python 3.12.5 and Lean 4.33.1, all 35 infrastructure tests, all 443 exact axiom checks and fresh kernel replay passed. No experiments were registered.

Of the 20 additional declarations, noCycle, functional and total have no axioms. The following 11 use propext, Classical.choice and Quot.sound. These are trace, replace, reforms, fit, reflect, oneSort, pair and obstruction in SortTransfer and safe, positive and negative in SortPathTest. In particular the proof splits on existence of a typing and does not implement a typing decision procedure. The other six use propext and Quot.sound.

## Independent reading

An independent reader reviewed the three Lean modules at eac2af7 against the problem, earlier criteria, definitions and axiom inventory. They found no substantive objection to the shape proof, paired sorts, descent, restoration of the binder, the two modes of replacement or the controls. They confirmed that Safe suffices for one-sort transfer and for the two-variable equivalence. Neither necessity of Safe nor unrestricted EP is established. The independent review was read-only. The replay above is separate.
