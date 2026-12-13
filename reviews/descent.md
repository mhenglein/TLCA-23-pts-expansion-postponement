# Checking the forced descent

13 December 2026 · [C020](../research/claims/C020.md) · [Code and audit revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/1206f9ccb27920ac8947e28100566b2567d73016)

## Integrator's checks

Read the statements and dependencies of Descent.trace, Forcing.assignment, Forcing.force, Stream.belowHead, Stream.sortedOut and DescentTest.sharp. The older context at a lambda in Trace is arbitrary. A trace requires an actual R body typing. It need not require the introduced product to be sorted. A lower bound for all such traces covers every tracing of a genuine proof. The trace extraction skips weakenings by allowing a typed variable mapping. The identity assignment in the particular context recovers the original subject.

The two occurrences of W in the crucial pattern can reduce separately, including the annotation of the identity under a new binder. A trace involving the uncontracted identity uses the type of its bound variable before instantiation. That type reduces from the shifted annotation by variable generation. The resulting type is a reduct of a substitution instance of the annotation. Deep permits exactly this. At an exposed product, the lower bound also accounts for arbitrary reductions after instantiation. The sorted witness uses the same declaration and call as the lower bound. The earlier C018 only ruled out an accessibility property with optional visits to reduced codomains.

The implication DescentTest.refute requires a fixed closed sequence, an initial empty-context R sorting, at least one usable initial product, and control of every product exposure. Its shape condition need not imply these other hypotheses. Neither the finite sequence nor the open variable obstruction proves its antecedent. The trace cost is specific to one choice of branches and is independent of an algorithm's search time or the number of β contractions.

## Independent objections and findings

An independent read-only review of the four modules at 1206f9c checked the exact x,f declaration order against Pair.Test, weakening in trace extraction, arbitrary instantiation, both identity choices, and independent reductions under both binders. The reader accepted the finite lower bound and the conditional refutation. They pointed out that the finite construction gives Follows from successor to predecessor. The opposite infinite direction remains unsupported. They recommended stating the reversed Lean order and the relaxed nature of traces explicitly. C020 now does both. The missing review link at the time of their inspection resolved when this file was added.

A separate researcher tried to produce the infinite family. They noted that if W reduces directly to ★ → B with B already sorted, K(I) has a direct sorting. This is a genuine limit to using the finite construction as a counterexample. It does not avoid the counted visit, since the proof uses the product W → B and needs a sorting of B. They also challenged assigning I the domain D by conversion. Stream.joined does not do that. It reduces the receiving function's assigned domain and the identity's assigned type to W → (★ → T). Here W reduces to ★ → T and B reduces to T. The unreduced companion B′ has an R sorting, but it is an application and cannot be a reduct of the exposed product codomain K(I). Both researchers agreed that the attempted loop with a variable-headed type fails. This does not exclude other recursion schemes.

## Verification

From clean code revision 1206f9c, ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with separate replay and scratch directories. macOS 15.7.9 on arm64, Python 3.12.5, Lean 4.33.1. All 35 infrastructure tests, 247 exact axiom checks and kernel replay passed. All 22 additions used propext and Quot.sound. No bounded experiment or external library was used. After integrating the paper at 320be73, the proof sources, imports and audit files were byte-identical to the checked revision.
