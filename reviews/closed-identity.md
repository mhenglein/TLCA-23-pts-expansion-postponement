# Review of the closed identity test

13 December 2026 · [Issue 90](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/90) · [C064](../research/claims/C064.md) · [Problem](../research/problem.md) · [Proof f36723e](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f36723e17dbce8e5673aa558c91a07c27fbf00e6)

## Mathematical reading

An independent reader reconstructed the closed test from [C062](../research/claims/C062.md) before opening any new Lean source. They found no counterexample and agreed on the two uses of (a,a,a), the way the assigned products meet and the two controls. They raised two objections to the first exposition. They considered the proof conditional until both were resolved.

1. The old argument in P cannot simply be used for Q. It would require a b-sorted reduct back in P. The formal argument instead reopens **only** the packed inputs directly in Q. [project](../formal/FrontierResearch/ClosedIdentityProjection.lean#L19-L45) translates into a conservative extension of Θ. The additional rule maps to the all-fresh triple. In [openBind and unpackQ](../formal/FrontierResearch/ClosedIdentityProjection.lean#L47-L92), restore the entire original prefix before applying the induction at the next domain. The final rule is (a,q,b). The new rule returns a and cannot give that conclusion. The old fork equivalence applies in Θ after projection.
2. The request for an equivalence under just the sorting X:a needs its own proof. [extract](../formal/FrontierResearch/ClosedIdentityResidual.lean#L44-L61) needs no such premise. [restore and pointwise](../formal/FrontierResearch/ClosedIdentityResidual.lean#L63-L79) use X:a without an input call. [exactOnCall](../formal/FrontierResearch/ClosedIdentityInput.lean#L89-L101) also handles X:b as obtained from an arbitrary R-typed input. These cases are separate. We have no equivalence under an untyped declaration.

The reader also noted why the earlier root objection in [C063](../research/claims/C063.md) does not apply. Arbitrary earlier declarations occur inside two annotations. The outermost application stays at the root. It never has to project an arbitrary context from one variable. The [paper investigation](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/91) covers revision of the exposition.

## Source reading

A separate reader compared all six Lean files with the historical question. They checked the embedding from P, projection only on the old inputs, independence of the reductions of the two copies of X, the direction of the assignment bounds and the three assertions quantified over arbitrary specifications. They found no mismatch. The phrase “one fixed system” specifies where the test runs. It does not assume a general EP proof for that system. The input alone gives a b-sorted reduct of **Y**. It supplies no such proof for X by mere conversion.

The [negative control](../formal/FrontierResearch/ClosedIdentityControl.lean#L52-L69) fails to type the start. The [positive control](../formal/FrontierResearch/ClosedIdentityControl.lean#L29-L51) excludes the declared arrow on every reduct of the argument and still types the exact contractum. Neither supplies a negative instance of EP.

## Verification

Lean 4.33.1 compiled the six files separately. In a local test the lead restated the criterion with the four lambdas, indices, empty contexts and both existential outputs expanded. The lead also checked that the input yields conversion and a b-sorted reduct of Y, and that a survivor is equivalent to an exact answer on each typed call.

In a separate checkout of f36723e with Lake cache reuse, `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` passed all 1,916 exact reports and fresh replay of all 305 modules. Of the 36 additions, one has no axioms, four use only propext, 27 add Quot.sound and four also use Classical.choice. No other axioms were used. The [issue log](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/90) records final readback. The general case remains open. [Issue 92](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/92) asks about sorting the identical subject in both judgments.
