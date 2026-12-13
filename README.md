# TLCA 23 · Expansion postponement in pure type systems

**The historical question remains open here.** Can every ordinary typing derivation use reductions alone, with at most one expansion at the root?

The [printed rule](https://tlca.di.unito.it/opltlca/problem23.pdf) reduces the old type. [Pollack and Poll](sources/README.md) expand it and check the new type. This changes which judgments survive.

Take one sort ★ with ★ : ★ and all products allowed. Declare x : ★. The type (λy:★. y) ★ reduces to ★. Ordinary conversion and one historical expansion can each give x that type. The printed rules can only leave x at ★.

[Proof of this distinction](research/claims/C001.md) · [Lean declarations](formal/FrontierResearch.lean) · [Exact judgments](research/problem.md) · [Current state](STATE.md) · [Proof route](research/PLAN.md) · [Index](research/INDEX.md)

With Python 3.12 and Lean 4.33.1, run `python3.12 scripts/check_formal.py` for the axiom audit and kernel replay. Run `python3.12 scripts/check.py` for repository checks.
