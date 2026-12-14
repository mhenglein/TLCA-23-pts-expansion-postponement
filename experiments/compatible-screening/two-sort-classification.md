# An independent classification for two sorts

This note supplies a mathematical oracle for the finite screen in this
directory. It concerns the `Joint`, `AtDomain`, `Twin`, `Separated` and
`Compatible` definitions in [the proof supplement](../../supplements/CloudPilot23.lean).
It does **not** decide historical expansion postponement. A specification
outside `Compatible` fails this sufficient condition; it need not admit any
typing counterexample.

The implementation in [reference.py](reference.py) has two independent
classification methods. The general method enumerates all closed relations
on at most three sorts. The two-sort method uses the theorem below instead.
Neither imports the production closure or its certificate checker.

## Definitions and exact theorem

Let the two distinct sort labels be 0 and 1. A specification consists of an
arbitrary subset of the four possible axioms and an arbitrary subset of the
eight possible product rules. Empty tables are allowed. Write

\[
 O_{ij}=\{q\mid(i,j,q)\in\mathrm{Ru}\},\qquad
 A_p=\{j\mid(p,j)\in\mathrm{Ax}\}.
\]

`Functional` means that every axiom source has at most one target and every
product-input pair has at most one output. Sort p is **active** when

\[
 \exists i,j:\quad j\in A_p\quad\text{and}\quad O_{ij}\ne\varnothing.
\]

This is the existential version of `AtDomain p i`. The required join uses
the **second** input of a product rule. A sort appearing as a rule result is
not thereby active.

For every two-sort specification:

1. `Joint` is diagonal if the specification is functional, and universal
   otherwise.
2. In the functional case `Twin` contains exactly the active diagonal
   pairs. In the nonfunctional case it is the square of the active-sort set.
3. `Separated` holds exactly when the specification is functional or at
   most one sort is active.
4. If `Separated` holds then `Compatible` holds. In the remaining case,
   `Compatible` holds exactly when all **nonempty** sets `O_ij` are equal.
5. In that remaining case the failed ordered rule pairs are exactly

   \[
   ((i,j,p),(k,l,q))\quad\text{with}\quad q\notin O_{ij}.
   \]

The last clause gives every failed pair, rather than only a yes/no answer.
An empty cell does not itself impose an obligation: the left rule must
already exist.

### Proof

In any functional specification, induction on the finite derivation of a
`Joint` pair shows its entries equal. This uses functionality of axioms at
the axiom constructor, and of rule outputs after the two induction
hypotheses at the product constructor. Every diagonal pair is included by
definition.

Conversely, a failure of axiom functionality immediately gives the two
distinct outputs as a `Joint` pair. A failure of rule functionality gives
them using diagonal pairs at the identical inputs. The two ordered versions
are both available. With only two sorts, these pairs together with the
diagonal are the entire relation. No transitive-closure step is used.

When `Joint` is diagonal, the first conjunct of `Twin p q` requires p = q.
The remaining domain witnesses then exist exactly when p is active: choose
the same domain index on both sides. When `Joint` is universal, there is no
constraint on the two domain indices, so `Twin p q` holds exactly when both
p and q are active. This proves clauses 2 and 3.

If `Separated` holds, the desired input can always be chosen in `Pick`.
When `Twin` holds the inputs are equal; when it does not hold, changing to
the desired input is expressly permitted. The desired rule therefore
verifies every `Compatible` obligation.

Otherwise both sorts are active and `Joint` and `Twin` are universal.
Every possible input in `Pick` is then the old input; equal old and desired
inputs give the same choice. For any existing left rule `(i,j,p)` and right
rule `(k,l,q)`, compatibility therefore asks exactly for `(i,j,q)`. Thus
each nonempty output set must contain every member of each other nonempty
output set. This is equivalent to their equality and gives precisely the
failed ordered pairs in clause 5.

## Counts, independently by finite arithmetic

There are `2^4 * 2^8 = 4,096` labeled two-sort specifications. Both label
orders are included; these are not counts modulo isomorphism.

| Class | Number of specifications |
| --- | ---: |
| Functional | 729 |
| Nonfunctional and separated | 1,494 |
| Compatible and not separated | 231 |
| Outside Compatible | 1,642 |
| Total | 4,096 |

Consequently there are 2,223 separated and 2,454 compatible specifications.

There are three functional possibilities for each of the two axiom rows
and four rule-input cells: no output, output 0, or output 1. The functional
count is therefore `3^6 = 729`.

For the other counts let `B` be the set of second rule inputs that occur.
If `B` is empty, no sort is active. If `B` is one fixed singleton, there
are `4^2 - 1 = 15` rule tables and four axiom tables making both sorts
active. Among these combinations, `3^2 - 1 = 8` rule tables and one axiom
table are functional. This gives `15 * 4 - 8 = 52` nonseparated tables for
each choice of singleton `B`.

If `B` contains both sorts, there are `15^2 = 225` rule tables and nine
axiom tables making both sorts active. The functional combinations number
`8^2 * 2^2 = 256`. There are therefore

```text
2 * 52 + 225 * 9 - 256 = 1,873
```

nonseparated specifications, leaving `4,096 - 1,873 = 2,223` separated ones.

To count the compatible specifications among these, require the same
nonempty output set in each occupied cell. There are three choices of this
set: `{0}`, `{1}`, or `{0,1}`. For one fixed singleton `B`, there are three
nonempty occupancy patterns for its two cells, hence nine rule tables.
This gives `9 * 4 - 6 = 30` nonfunctional combinations with both sorts
active; the six subtracted combinations use a singleton output set and
functional axioms. For `B` containing both sorts, there are
`3 * 3^2 = 27` rule tables. The corresponding count is
`27 * 9 - 18 * 4 = 171`. Thus the compatible, nonseparated count is

```text
2 * 30 + 171 = 231,
```

and the count outside Compatible is `1,873 - 231 = 1,642`.

The two reference algorithms also agree on all relation sets, booleans and
failed ordered pairs over all 4,096 specifications. The arithmetic above is
independent of that enumeration.

## General oracle: intersect all closed models

For up to three sorts, start with the diagonal and the common-source axiom
pairs. Enumerate every binary relation containing these required pairs. A
candidate relation is closed when, for every ordered pair of rules
`(i,j,p)` and `(k,l,q)`, membership of `(i,k)` and `(j,l)` implies membership
of `(p,q)`.

At least one closed model exists: the universal relation. The intersection
of all such models contains the required pairs and is itself closed. If
both premise pairs belong to the intersection, they belong to every model,
so the output pair belongs to every model as well. The intersection is
therefore the least closed relation and equals `Joint`. This is a semantic
enumeration, not the worklist or repeated-insertion algorithm used in the
production screen.

After obtaining that exact relation, the general oracle checks the
existential definition of `AtDomain`, then `Twin`, and enumerates all
permitted old/desired input choices for each relevant ordered rule pair.
The three-sort bound belongs to this exhaustive validation oracle, not to
the mathematical sufficient condition or production fixed-point algorithm.

## Adversarial controls

These are table checks, not typing counterexamples.

### Joint must not be transitively closed

With three sorts, axioms

```text
(0,0) (0,1) (1,1) (1,2)
```

and no rules, `Joint(0,1)` and `Joint(1,2)` hold but `Joint(0,2)` does not.
A graph connected-component implementation would give an incorrect result.

### A mixed input choice can be necessary

Take three sorts, axioms

```text
(0,0) (0,1) (0,2) (1,0)
```

and rules

```text
(0,2,0) (1,2,0) (0,0,1) (1,0,1).
```

`Joint` is universal, the active sorts are exactly 0 and 1, and `Twin` is
their square. The specification is compatible but not separated: retain
the old first input and choose the desired second input.

Specifically, from old rule `(0,2,0)` to desired rule `(1,0,1)`, retaining
both old inputs cannot give output 1, and choosing both desired inputs is
forbidden by `Twin(0,1)`. The sole permitted repair is `(0,0,1)`.

### Ordered rule pairs matter

With two sorts, all four axioms, and rules

```text
(0,0,0) (0,0,1) (1,1,1),
```

the ordered pair from `(1,1,1)` to `(0,0,0)` fails because `(1,1,0)` is
absent. The reverse pair succeeds using `(0,0,1)`. Testing only one
arbitrary orientation of each rule pair is unsound.

## What this does not establish

The theorem classifies finite **signature conditions**, not the existence
of a missing reduction-only sort in any context. It introduces no bound
on typing derivations because it does not enumerate terms or derivations.
The 1,642 specifications outside the sufficient condition remain undecided
by this screen. Even simultaneous `Twin` activations are only the stated
syntactic premise; a certificate of a missing permitted rule is not a
certificate of failure of historical postponement.
