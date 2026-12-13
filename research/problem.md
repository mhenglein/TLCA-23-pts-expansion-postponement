# TLCA 23. Can every expansion wait until the last step?

[Adams's sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) asks about **every** pure type system. We distinguish its display from [Pollack's conjecture](../sources/README.md). The input in both cases is a finite ordinary derivation. Preserve its exact context, subject and type, up to bound names.

## Common rules

Take any set S of sorts, any relation Ax on S and any ternary relation Ru on S. These can be empty, infinite or multivalued. Use variables, sorts, application, annotated λ and dependent Π, modulo α. Contexts list distinct variables from oldest to newest. Extend by fresh names only. Write →* for zero or more compatible β contractions (including below binders and in annotations), with capture-free substitution. Write ≡ for the equivalence closure.

For each judgment J use the same J throughout these rules.

- Empty context derives s : t if Ax(s,t).
- From Γ J A : s derive Γ,x:A J x : A.
- From Γ J m : T and Γ J A : s derive Γ,x:A J m : T.
- From Γ J A : s and Γ,x:A J B : t derive Γ J Πx:A.B : u if Ru(s,t,u).
- From Γ,x:A J b : B and Γ J Πx:A.B : s derive Γ J λx:A.b : Πx:A.B.
- From Γ J f : Πx:A.B and Γ J a : A derive Γ J f a : B[a/x].

Ordinary D adds conversion from Γ D m : B and Γ D A : s with B ≡ A to Γ D m : A.
Reduction-only R adds just the move from Γ R m : A to Γ R m : B when A →* B. It needs no formation premise.

## Two targets for Γ D m : A

1. **Literal display.** Derive Γ R m : A or end with Γ R m : B, Γ R B : s and B →* A. This second alternative is subsumed by reduction. If the input itself used only the two printed rules, every printed expansion could simply be relabelled. That observation says nothing about replacing ordinary conversion.
2. **Historical EP.** Derive Γ R m : A or end with Γ R m : B, Γ R A : s and A →* B. Both premises must be completely free of expansion. No expansion is allowed in context formation, argument typing or product formation. This is the substantive target.

For the second question the usual weaker-looking conclusion ∃B, A →* B and Γ R m : B suffices **if proved uniformly**. Ordinary correctness of types gives either a bare sort A (then B = A), or Γ D A : s. Apply the uniform conclusion also to this last derivation. A sort cannot reduce, so Γ R A : s. The other direction follows by reading the last inference. No sorting assumption on every sort is needed.

[Research plan](PLAN.md) · [Evidence and prior work](../sources/README.md)
