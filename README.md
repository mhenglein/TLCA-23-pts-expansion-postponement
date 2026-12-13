# TLCA 23 · Expansion postponement in pure type systems

[One open call tests cofinality](output/pdf/one-open-call.pdf) · [One test for expansion postponement](output/pdf/parallel-development.pdf) · [One codomain for two premises](output/pdf/one-codomain.pdf) · [Reviews](reviews)

**The historical question remains open here.** Can every ordinary typing derivation use reductions alone, with at most one expansion at the root?

**[A positive case and a smaller remaining test](research/claims/C013.md).** Postponement holds if no result sort of a product rule occurs as a domain sort of any product rule. For every specification it suffices to pass a lambda to another lambda at the exact type of its parameter. Substitution works immediately. The open step is to follow later reductions of the substituted body, possibly by reducing both the subject and its type further.

**[One identity call tests which reductions a proof can follow](research/claims/C011.md).** Under the closure laws in the paper, handling this call forces the chosen paths to reach a further reduct of every requested term. We still need those paths to preserve product formation. If Πx:A.B is sorted without expansion and B moves to C along a chosen path, can we also sort Πx:A.C without expansion? [The typed version](research/claims/C012.md) uses an extra argument that disappears.

**[An exact type to test](research/claims/C008.md).** A number k attached to a reduction-only proof determines a single judgment. Develop its term once and its assigned type 1+k times, leaving the context fixed. Historical postponement is equivalent to every such judgment being derivable without expansion. One failure would disprove it. The [remaining product step](research/questions/Q007.md) is open.

**[One complete development of a lambda suffices as a test](research/claims/C006.md).** Start with a lambda typed without expansion. Reduce a suffix of the context, checking each new declaration. Contract the redexes already present in the annotation and body in parallel. Can any further reduct of this lambda be typed without expansion at a reduct of the original product? [This is open](research/questions/Q005.md).

A closed example needs two rounds on its type even though its term finishes in one round. [The exact delay can be any natural number](research/claims/C007.md). Each example succeeds after finitely many rounds.

**[It is enough to handle direct calls](research/claims/C005.md).** Suppose (λx:A.b) a has type T without expansion. Substitute a for x and reduce as far as you like. Can you always reduce a little further, possibly zero steps, to a term typable without expansion at some reduct of T? The context stays fixed. [This is the remaining problem](research/questions/Q004.md).

[The application test](research/claims/C004.md) is equivalent to historical EP. Take an application typed at a sort without expansion. Reduce it and optionally reduce a suffix of the context, checking each new declaration without expansion. Can some further reduct still be typed at the original sort without expansion? [This is open](research/questions/Q003.md).

[The first note proves another equivalent condition](research/claims/C002.md). Suppose a function body has type B, but removing expansions gives it a reduced type C. Can we choose a type convertible to B that works for both the body and its dependent function type, without any expansion? [The remaining gap](research/questions/Q002.md) is to find that type or rule out every choice in one example.

The [printed rule](https://tlca.di.unito.it/opltlca/problem23.pdf) reduces the old type. [Pollack and Poll](sources/README.md) expand it and check the new type. This changes which judgments survive.

Take one sort ★ with ★ : ★ and all products allowed. Declare x : ★. The type (λy:★. y) ★ reduces to ★. Ordinary conversion and one historical expansion can each give x that type. The printed rules can only leave x at ★.

[Proof of this distinction](research/claims/C001.md) · [Lean declarations](formal/FrontierResearch.lean) · [Exact judgments](research/problem.md) · [Current state](STATE.md) · [Proof route](research/PLAN.md) · [Index](research/INDEX.md)

With Python 3.12 and Lean 4.33.1, run `python3.12 scripts/check_formal.py` for the axiom audit and kernel replay. Run `python3.12 scripts/check.py` for repository checks.
