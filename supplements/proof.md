# Excluding conflict in compatible specifications

[Source](CloudPilot23.lean) · [Project](../README.md)

From the repository root run `python3 -I supplements/replay.py` with Python 3.11 or newer and the project’s pinned Lean toolchain on PATH. This independent check compiles the imported sources in a temporary directory, runs a fresh kernel replay and checks the dependencies of every declaration in the supplement. It leaves the main import list unchanged.

## Original research note

The original checks below describe the development layout. Use the command above for this edition.

Original handoff on issue 122 comment 7693294709, cloud-01-23.
Base d5ffc42d26658f9278216e1efcda4b8c745dfef3.
Lean module FrontierResearch.CloudPilot23. Historical orientation of research/problem.md.
D means ordinary conversion. R permits reduction on the assigned type.

## Result and finite test

For every Compatible specification, context Γ, literal product H and sorts p,q,

    Γ ⊢R H : p    Γ ⊢D H : q    imply    Γ ⊢R H : q.

Thus Conflict is impossible at every length threshold. Its prohibition on all
reducts already fails at H. No inhabitant, cofinality or normalization is
needed. By C085, for each threshold failure of historical EP is equivalent
to Gone or AtLambda. Neither has been excluded here.

* J is C026 Joint. Start with the diagonal and all pairs of axiom targets
  from a common source. Close under pairing outputs of rules with both
  corresponding inputs in J. Use the least closure, no transitive closure.
* I(p) contains i just when some p:j and rule (i,j,k) exist.
  Twin(p,q) means J(p,q) and some i in I(p), k in I(q) satisfy J(i,k).
* Separated requires every Twin pair to be equal. This suffices for
  uniqueness of ordinary sort assignments to the same application.
  Functionality implies it by induction on J.
* Compatible is weaker. For each ordered pair of rules (i,j,p),(k,l,q)
  with J(i,k), J(j,l), require a rule (s,t,q). Choose s from {i,k},
  retaining i if Twin(i,k). Choose t from {j,l}, retaining j if Twin(j,l).
  Under Separated always choose k,l, since forced choices agree.

These are syntactic tests. On n finite sorts at most n² distinct J insertions
are possible, followed by finite joins and at most four choices per rule pair.
The proof also works for infinite tables. No empirical search or seeds.

## Proof and dependencies

Keep the domain sort in C026's application calculation. From f a : p in D,
generation gives f : Πx:A.B, a : A and B[a/x] convertible to p. Ordinary
correctness and generation give A:i, B:j under its binder and (i,j,k).
Instantiate B. By confluence and irreducibility B[a/x] reduces to p.
Ordinary subject reduction and generation give p:j. Thus i belongs to I(p).
Repeat at q. SortPaths.commonDomain applied to the two typings of f and
product inversion make the two domains convertible. SortPaths.joint gives
J on their sorts and on p,q. This proves twin.

Induct on the same subject with one R sorting and the desired D sorting.
Require absence of Twin only if the subject is an application. There
soundness R to D and twin contradict the requirement. Variables use unique
lookup, sorts reuse the D axiom in the R-valid context, lambdas cannot
have sort types. For products invert R by Pair.form and D by Uniqueness.view.
The component pairs are joint by soundness and ordinary comparison in the
same contexts. Apply Compatible. Keep each old R premise or recurse for a
changed input, where Twin is excluded. Form at q in R. The binder annotation
never changes. No subject reduction in R is assumed.

## Controls

Take e,q,r with just self axioms and rules

    (e,e,e) (e,e,q) (q,e,q) (r,q,q).

T = Πx:e.e has both R sorts e,q in the empty context. Both are active.
J preserves membership in {r} since no rule returns r. But I(e) = {e,q},
I(q) = {r}, I(r) is empty. Thus Separated holds even with genuine product
ambiguity. Rule output functionality fails. The e subsystem includes ★:★.
The tempting extension to a D sorting of a reduct fails. In Lean, (λx:e.T)e
has R sort e and reduces to T, yet lacks even D sort q by appUnique.

For strictness of Compatible over Separated take Bool, all axioms and just
(false,false,b) for both b. Retain both old inputs. The two distinct sorts
are Twin. Indeed (λx:false.false) false has both R sorts by choosing either
body sort and using b:false to form the function type (ordinary readback).

## Comparison and next test

Siles, [thesis](https://www.lix.polytechnique.fr/~vsiles/papers/thesis.pdf),
pp. 35–36, Thm 2.1.12 and Lemma 2.1.13, gives the ordinary telescope
comparison attributed to van Benthem Jutting. Poll, [author PDF](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf),
Problem 5 and Thm 12, studies EP with a normalizing-types hypothesis for
the theorem. See sources/README.md on arrow discrepancies and Barthe.
Checked those PDF passages and the repository survey. No priority claim.

C026 already gives J, activation and common domains. The extra restriction
here couples the two activations via their domain sorts. In the three-sort
table (e,q) is joint by the first two rules and starts a C026 route.
C049 reaches active diagonal (e,e) by those same rules. Thus its inert
endpoint test does not suffice and both C026 and C050 rule tests fail
on (r,q,q) with no (r,e,*). Their EP conclusions have different targets.
C063 mixes premises for special tables. C065 gives same-subject recovery
for a fixed system and target b from any R typing. Here the premise is
an R sort and the target is arbitrary on products across a syntactic class.
No exact duplicate found in this limited check.

Next test outside Compatible. When a required input change is blocked by
Twin, can both activations be realized by one function with the same
argument and a missing R sort? Jointness alone does not certify this.

## Verification

From formal with the pinned Lean 4.33.1 run

    lake build FrontierResearch.CloudPilot23
    lake env leanchecker --fresh FrontierResearch.CloudPilot23

Import that module and run #check and #print axioms for every declaration
named by def, inductive or theorem in FrontierResearch.CloudPilot23.
Targeted build, fresh kernel replay and all 15 theorem checks passed.
Only propext, Quot.sound and Classical.choice occur. No project-wide audit.
One independent static read of the core proof and three-sort table found
no gap. The boundary and Bool controls were added after that reading.
