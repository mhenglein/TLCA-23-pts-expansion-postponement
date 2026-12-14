# Two binders and a fixed sort body

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Formal proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/85340cc4e067956dbcbb72c931b125946b9f15c5) · [Review and reproduction](../reviews/joint-check.md)

In the fixed [marker system M](2026-12-14-sort-marker.md), consider

    f(X)    = λd:b.λx:X.m
    T(X,p)  = Πd:b.Πx:X.p

with d unused. Both m and b are literal sorts. The sole varying part of the subject is X. Use the empty context. Assume

    ⊢R f(X) : T(X,m)        ⊢R T(X,m) : b
    ⊢D f(X) : T(Y,b)        ⊢R T(Y,b) : b.

**Theorem.** [Historical EP](../research/problem.md) for every specification is equivalent to asking whether f(X) always has an R type below T(Y,b). Here below means reachable by zero or more assignment reductions. The last premise already supplies the required sorting of the target. Thus inference below that target suffices for the historical conclusion in this test.

The result still holds if X and Y must be the embedded products from a [C064 square](../formal/FrontierResearch/ClosedIdentityTest.lean). They have the same domain and their codomains each contract once to the same term. None of the reductions of f(X) are used to meet the typing request. The implication remains open. [JointCriterion.binders and square](../supplements/joint-check/JointCriterion.lean)

## Exact meaning of a successful reply

Use Q of C064, before adjoining m. Let X have R sort a in Q. Identify old labels and terms with their embeddings. Write

    Answer(X)  iff  some X ↠ Z has ⊢R Z:b in Q.

Here and below X is closed. For any Y convertible to X in M we have two pointwise equivalences.

| Request on f(X) in M | Necessary and sufficient condition in Q |
| --- | --- |
| R at T(X,b) | X itself has R sort b |
| R at a reduct of T(Y,b) | Answer(X) |

[JointLambda](../supplements/joint-check/JointLambda.lean) proves these by first applying f(X) to b. In R an assigned product below T(Y,b) still starts with b. Application yields a typing of f(X) b at a reduct of Πx:Y.b. The [marker inversion](../supplements/sort-marker/MarkerRead.lean) then extracts an intermediate domain Z. It is below X and reduces to the domain used in that typing. The rule with first input b forces the inner product to have sort b. Reflection and the kind comparison give the old R sorting Z:b.

When the requested domain is exactly X, the same argument gives a reduction back from Z to X. Applying [Same.below](../formal/FrontierResearch/SameSubjectTest.lean) after reflection gives X:b itself in R. It uses ordinary subject reduction and the pre-existing R typing X:a. No R subject reduction is assumed. See [JointCompare.literal](../supplements/joint-check/JointCompare.lean).

Conversely, type λx:X.m at Πx:X.b. Given X ↠ Z with Z of R sort b, reduce its assigned domain to Z before adding the outer binder. The resulting assignment is T(Z,b). Join Z and Y and use assignment reduction again. For the exact case just take Z = X.

The first assignment T(X,m) uses m:q and the rule (a,q,b) to form its inner product, where q is the embedded terminal sort. If Y has R sort b in Q, ordinary conversion permits T(Y,b) by changing the inner domain before forming the outer product. Both proposed types therefore have R sort b. These constructions give the four premises on every C064 square. Recovery supplies Answer(X), hence the closed identity test by [C064 restoration](../research/claims/C064.md). This gives universal EP. In the reverse direction apply EP directly in M and drop the optional final expansion.

## Why fixing the original domain is too strong

Use [the old closed example](../formal/FrontierResearch/SameSubjectControl.lean). Its products X = wrap U and Y = wrap V have R sorts a and b respectively in Q. Both contract to wrap W. That common reduct has R sort b, but X itself has no ordinary sort b. Thus the second row of the table succeeds and the first fails.

For this same example [boundary](../supplements/joint-check/JointCriterion.lean) proves failure of the stricter [Compare](../supplements/sort-recovery/Recovery.lean), which preserves all domains when changing a terminal sort. [JointBoundary.actual](../supplements/joint-check/JointBoundary.lean) also constructs a [critical lambda](../supplements/domain-lists/DomainSite.lean) with a blocked product formation. The one-argument call still admits a reduct of its requested type. These facts prevent using either failure as an EP counterexample.

## Other consequences of combining the proofs

[JointTransfer](../supplements/joint-check/JointTransfer.lean) checks two further consequences.

* In each specification, switching between literal sorts on the same R-typable subject is equivalent to passing the [double-application test](../supplements/domain-lists/DomainDouble.lean). So universal EP is equivalent to that test in M alone.
* If such switching holds, any ordinary sort of a convertible term occurs cofinally in R whenever R sortings are cofinal. Join the requested reduct with the ordinarily typed term, ask for a further R sorting, and switch there. No finite palette is required. In the [two-sort table](../supplements/domain-lists/DomainTable.lean) with axioms 0:0, 1:1 and rules 000, 001, 011, the rule pair 001 and 011 against 000 gives a [changed self-loop](2026-12-14-sort-lift.md) at (1,0). Yet every loss is impossible by the domain-list condition. Thus that cycle alone cannot certify a missing sort.

The example answers the question of whether the unchanged product domains suffice. They can fail even on a positive instance. The next issue is to identify which failures persist below all assignments of the body.
