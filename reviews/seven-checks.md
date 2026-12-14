# Joint verification of C069 through C072

14 December 2026 · [Source revision 66ae0bc](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/66ae0bcad4e110bf0cf8c26499c973101f44e2f4) · [Exact question](../research/problem.md) · [Integration issue 101](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/101)

All four results concern the historical rule. Each is partial. None supplies a counterexample or proves the universal assertion. The [literal counterexample](../research/claims/C001.md) is unchanged.

| Scope and independent reading | Modules added | Exact axiom reports | Without axioms | With propext and Quot.sound | Also with Classical.choice |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Deferred sort test](deferred-sorts.md) | 4 | 27 | 2 | 20 | 5 |
| [Identity contraction](normal-identity.md) | 3 | 17 | 3 | 8 | 6 |
| [Unique assignment](normal-pair.md) | 3 | 13 | 2 | 8 | 3 |
| [Bare family](bare-stop.md) | 2 | 9 | 2 | 6 | 1 |

The three axiom columns are disjoint. The [inventory](../formal/audit.json) records the exact set for each declaration. In particular, counting, normality and the displayed identity step have no axiom dependencies. The new one-sort equivalences use propext and Quot.sound. Their universal versions also use Classical.choice. The lower bound with reflection uses all three.

## Replay

On 14 December at 01:06–01:08 UTC a clean clone at 66ae0bc passed the following check. The local run reused the previous compiled Lake cache for unchanged files. It did not reuse the kernel replay.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py
```

Lean 4.33.1 checked 2,089 declarations in the exact inventory. The fresh replay through FrontierResearch covered 336 local modules. The Git tree for formal at the proof commit was `792dd3df3c3f987302a8714d0e2426e969944e0a`. SHA-256 for formal/audit.json was `f364dd875e3a442140acc573bfcfdecc2b059b4c08a4437489c142f81e486eef`. The [check script](../scripts/check_formal.py) also checks import coverage. See [issue 101](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/101) for the integrated revision, clean reproduction receipt, CI and public readback. The finite experiment has its own verdict and cannot establish these unbounded claims.

## Source check

The 14 December search covered the original [problem listing](https://tlca.di.unito.it/opltlca/opltlcasu30.html), [Poll's result](https://kar.kent.ac.uk/21695/), the exact phrase “expansion postponement” with pure type systems, cut elimination, 2026, Lean and GitHub, and the [recent continuation paper](https://hexagonmath.org/pdf/2612.00120v1) p. 1. Its input is already cut-free. No verified solution for arbitrary ordinary derivations emerged. This limited search gives no priority claim. See [the existing bibliography](../sources/README.md) for the primary definitions, previous results and limits.
