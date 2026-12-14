# A single erasing call tests expansion postponement

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Two steps](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6997ccc956b11a497a0b1635a9a396f7ec2b5d09) · [One step](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af70001e3dad5dccf032517e432116947caf7bd1) · [Checks and review](../reviews/sort-marker.md)

Take the application

    E(A) = (λu:A.g) g.

One contraction gives the sort g. Suppose the annotation A itself reaches a fixed sort m in two weak-head steps, A → B → m. Suppose both E(B) and g already have the two required typings using only assignment reduction. Can we recover the second typing on E(A) itself?

**Theorem.** In the single system N defined below, this question is equivalent to [historical expansion postponement](../research/problem.md) for all pure type systems. More precisely the question asks for the implication

    ⊢R E(A) : g    and    ⊢D E(A) : b    imply    ⊢R E(A) : b.

Here D permits ordinary conversion. R only reduces the assigned type. Use the empty context throughout. The two required typings on the two immediate reducts are R at g and R at b. The contractions are the root step and the step in the annotation induced by A → B. There can be other contractions. The answer to this question remains open.

[MarkerCorners.cornerCriterion](../supplements/sort-marker/MarkerCorners.lean) formalizes this equivalence. [MarkerOne.oneCriterion](../supplements/sort-marker/MarkerOne.lean) also works if one only requires A ↠ m and drops the conditions on the two immediate reducts. Both tests demand the original term with its literal annotation. The length bound controls the head computation only. It gives no bound on the syntax or normalization of erased subterms.

## Two steps to a sort

Use the fixed system Q of [C064](../research/claims/C064.md). Call its two distinguished sorts a and b. Write q for the embedded terminal sort of the earlier system. Add one fresh sort m with axioms m:m, m:b, m:q and no new product rules. Write M for this extension. Throughout, identify old terms with their images. Define

    Answer(X)  iff  some X ↠ Z has ⊢R Z : b in Q.
    t(X)       = bottom(a) X
    w(X)       = (λd:b.λx:X.m) b t(X)
    v(X)       = (λx:X.m) t(X).

Assume ⊢R X:a in Q. The construction of [bottom](../supplements/persistent-sorting/PersistentSorting.lean) gives ⊢R t(X):X in M using a:a and (a,a,a). The two weak-head steps w(X) → v(X) → m erase both arguments. Neither reduction requires a step in X or t(X).

1. **First assignment.** The inner lambda has type Πx:X.m by m:m, m:q and (a,q,b). That product has sort b. Thus (b,b,b) permits the outer lambda. Applying twice gives ⊢R w(X):m.
2. **Request.** The inner lambda also has type Πx:X.b by m:b, b:b and (a,b,a). That product has sort a. If Y is convertible to X and ⊢R Y:b in Q, the product Πx:Y.b has sort b. In D convert the inner assignment to this product before introducing the outer lambda and convert the argument to Y. This gives ⊢D w(X):b. If X ↠ Y, both conversions can be done by assignment reductions, giving ⊢R w(X):b. Independently, v(X) already has both assignments in R using X itself.

These constructions are in [MarkerCall](../supplements/sort-marker/MarkerCall.lean) and [MarkerCorners.both](../supplements/sort-marker/MarkerCorners.lean).

## Reading any successful assignment

We prove the pointwise equivalence

    ⊢R w(X):b in M    iff    Answer(X).

The key is to inspect the assignment used to form the outer lambda **before** reductions of the type of the first application. Invert both applications and both introductions. The written outer domain is b. Its only sort is b, and all rules of M starting at b require second input b. Hence the chosen inner assignment is sorted at b under d:b. It is a reduct of Πx:X↑.p for a literal sort p assigned to m. Here ↑ weakens X under d.

Substitute b for d in both the typing and the reductions. This gives a product Πx:Z.p sorted at b, where X ↠ Z and Z further reduces to the domain used by the second application. The result b forces p = b because a sort cannot contract. This argument allows arbitrary assignment reductions. See [MarkerRead.fromOnce](../supplements/sort-marker/MarkerRead.lean).

Invert Πx:Z.b at b. The domain is sorted at some i with rule (i,b,b). [MarkerSystem.inside](../supplements/sort-marker/MarkerSystem.lean) reflects the reduct and its sorting into Q. In Q, the original sorting X:a transports to Z in D. The kind comparison for two assignments of Z excludes the old-label case of (i,b,b), leaving i = b. This proves the forward implication. The reverse implication is step 2 above. See [MarkerExact.pointwise](../supplements/sort-marker/MarkerExact.lean).

For each C064 square, choose X and Y to be its two closed products. Their common reduct gives conversion and their original R typings lift to Q. Recovery at b on w(X) now supplies Answer(X). C064's restoration theorem gives recovery for the closed identity call. Its restricted criterion gives universal EP. In the other direction EP applied to any ordinary assignment at a literal sort gives that very sort in R, since the target sort must reduce to the R assignment and has no proper reduct. See [MarkerCriterion](../supplements/sort-marker/MarkerCriterion.lean), including the universe transfer via HeadCall.universal.

In particular each of the following conditions is equivalent to universal EP.

* In M, for any context and subject already assigned some sort in R, every ordinary sort of the same subject is available in R.
* In M, if a closed w reaches m in two weak-head steps and has R sort m and D sort b, then it has R sort b.
* The latter implication holds just for the specified w(X) with ⊢R X:a in Q.

## Reducing the head computation to one step

Extend M to N with g:g, g:m, g:b and the single rule (m,g,g). For A ↠ m, an R sorting of A at m gives E(A):g in R via (m,g,g). A sorting at b gives E(A):b via (b,b,b). In R reduce the assigned domain to m before applying to g:m. In D one may instead convert the argument to A.

Conversely, an R assignment E(A):b needs an R sorting of A at some i and a rule (i,b,j). This follows by inversion, since the assigned body type is a literal sort and b has only sort b. Take A to be the embedding of w(X). The extension reflects this sorting back to M. Reflection follows by induction on the derivation with an old context and subject. In the product case the one new rule requires a fresh sort on the body, impossible by induction.

Ordinary subject reduction from w(X) to m limits i to m, b or q. The terminal q has no axiom, whereas a sort assigned to an application must have one. No rule starts (m,b). Thus i = b. This proves

    ⊢R E(w(X)):b in N    iff    ⊢R w(X):b in M    iff    Answer(X).

Use B equal to the embedding of v(X). Both E(B) and g have both R assignments by the constructions above. This proves the reduction even with all the side conditions in the question. See [MarkerShell](../supplements/sort-marker/MarkerShell.lean), [MarkerOne](../supplements/sort-marker/MarkerOne.lean) and [MarkerCorners](../supplements/sort-marker/MarkerCorners.lean).

This is a reduction of the open question. It supplies neither a general lifting of typings across that step nor a failing instance.
