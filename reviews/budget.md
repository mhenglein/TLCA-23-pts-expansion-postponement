# Review of the graded bound

13 December 2026. [Claim](../research/claims/C008.md) · [Proof](../formal/FrontierResearch/Budget.lean)

An exploratory reader tested the idea of induction on k alone. They proposed the identity on Aₙ from C007 as an example of an expensive hidden product. That particular count does not hold for Grade. Aₙ has a long development, but its visible call uses the original domain ★. Its other application heads are syntactic applications. The derivation therefore admits grade zero. The warning about proving termination is still relevant. In particular a product has grade zero regardless of the grades of its premises. The actual implication proved here takes the product fact as an explicit hypothesis.

The integrator checked both orientations of the charge, development before substitution in Images, and why the contracting case needs the second conclusion of Output. The context bound uses a maximum of declaration lengths and 1. The argument uses neither functional sorts nor a sorting axiom for every sort.

A fresh checkout at 167bff423fe6a2d7494a5079f67f3e0246d70393 passed 35 infrastructure tests and 46 exact axiom audits with kernel replay on Lean 4.33.1 and Python 3.12.5. No bounded search was used. Reproduce from a clean checkout with an unused output path.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-23-budget-check
```

A separate reviewer read the clean proof commit against the historical problem. They checked coverage, the direction of Use.direct, Images at every positive index, the extra Body conclusion, product restoration, both equivalences and the sharpness controls. They found no gap in those statements. They flagged the order of contexts. The problem writes extensions on the right. Lean stores the newest binder first, so index zero refers to that rightmost extension. This changes the representation only. They also confirmed that neither Fixed nor Products was established unconditionally.
