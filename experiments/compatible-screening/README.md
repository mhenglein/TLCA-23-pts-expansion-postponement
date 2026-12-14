# Exact finite screening for Compatible

This tool evaluates the sufficient condition in
[the conflict-exclusion supplement](../../supplements/proof.md). It gives an
explanation for every successful or failed ordered rule-pair obligation.
**Historical expansion postponement is always reported as `UNKNOWN`.**

A passing `Compatible` test invokes the existing supplement's `noConflict`
theorem: C085's conflict mechanism is impossible for that specification at
every context-length threshold. The other failure mechanisms remain open.
A failed test only locates the boundary of that sufficient condition.

The complete two-sort classification, with an independent ordinary proof
and finite counts, is in [two-sort-classification.md](two-sort-classification.md).
[Issue #123](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/123)
coordinates this contribution with the active research.

## Run it

Use Python 3.11 or newer; no third-party packages are needed. From the
repository root:

```sh
python3 experiments/compatible-screening/screen.py experiments/compatible-screening/examples/three-sort.json > /tmp/compatible-report.json
python3 experiments/compatible-screening/verifier.py /tmp/compatible-report.json
python3 -B -m unittest discover -s experiments/compatible-screening -p test_screen.py -v
python3 experiments/compatible-screening/enumerate.py --output /tmp/compatible-enumeration
```

`screen.py` and `verifier.py` also accept `-` for standard input. Valid
classification returns exit code 0 for either criterion outcome. Malformed
input or a rejected certificate returns 2 and an explanation on stderr.
An absent permitted rule is not an execution error or a typing counterexample.

The enumeration's deterministic [stored receipt](../../results/compatible-screening/summary.json)
includes the source hashes, all 4,096 labelled two-sort tables, the five
empty/one-sort boundary tables and four controls on two or three sorts. It also
saves independently verified certificates for the controls and smallest
outside-class tables. These are standalone checks; the shared experiment
manifest and default repository test discovery have not been changed.

## Input contract

A specification is a JSON object with exactly these three keys:

```json
{
  "sorts": ["0", "1"],
  "axioms": [["0", "0"], ["1", "0"]],
  "rules": [["0", "0", "0"], ["0", "0", "1"], ["0", "1", "0"]]
}
```

Sort labels are distinct nonempty strings. Every axiom and rule entry must
use a declared label, in the indicated order. An empty sort set and empty
relations are permitted. Repeated axiom or rule entries are normalized as
sets; repeated sort labels and unknown keys are rejected. The report sorts
labels and relation rows, so permutation of the input lists does not change
the result. The input object is never modified.

## Algorithm and certificate contract

`Joint` uses exactly its three Lean constructors: diagonal pairs, pairs of
axiom targets from one source, and pairs of rule outputs whose corresponding
inputs are already joint. The production computation repeatedly inserts
missing pairs; at most `n²` distinct pairs can be inserted. There is **no
transitive closure**. Diagonal pairs are included even for unused sorts.

Each reported pair has a constructor witness. Product witnesses refer only
to previously justified input pairs. The independent verifier checks these
finite derivations and also checks that the reported relation is closed
under every constructor. Derivation soundness gives one inclusion; closure
gives the other. This proves exactness of the reported least relation,
rather than merely checking that a fixed point was reached.

The report then supplies witnesses for `AtDomain(p,i)` and `Twin(p,q)`.
The verifier separately checks their witnesses and their completeness by
quantifying over the entire finite table. In particular, `AtDomain`
connects an axiom's target to the **second** input of a rule.

Every ordered pair of rules with joint corresponding inputs appears in
`rule_pairs`. For each input independently, `Pick` permits the old sort, or
the desired sort when that pair is not `Twin`. Retaining the old sort is
always permitted, including when old and desired coincide. All combinations
are considered, including mixed choices. A non-null `witness` is an actual
rule with permitted inputs and the desired output. A null witness certifies
that every permitted input combination is absent. The two orientations of
a rule pair are separate obligations.

Certificates include SHA-256 hashes of the defining Lean files. Verification
rejects a certificate referring to different local sources. This binds the
Python interpretation to a reviewed source revision; it is not a new
Lean proof of the Python implementation.

For `n` sorts, `a` axioms and `r` rules, the closure uses at most `n² + 1`
passes over `r²` rule pairs. Remaining stages use finite table joins, at most
`n⁴` domain-pair checks and at most four choices per relevant rule pair.
Output has at most `n²` rows for each relation and `r²` obligation rows.
The reference oracle enumerating closed relations is intentionally limited
to three sorts. The production checker and certificate verifier accept any
finite table that fits available resources. Exhausting resources establishes
no mathematical negative result.

## Independent checks and controls

Three different arguments check each of the 4,096 two-sort outputs:

1. The certificate verifier checks finite proofs and closure, without calling
   the production algorithm.
2. The general reference oracle intersects every closed relation containing
   the required diagonal and axiom pairs.
3. A separate two-sort theorem characterizes the relation and the permitted
   cell profiles directly, without closure iteration or model enumeration.

The test suite also rejects corrupted or incomplete certificates and accepts
alternative valid witnesses. This distinguishes semantic checking from
comparison against one deterministic proof representation.

| Control | Purpose |
| --- | --- |
| [Three-sort table](examples/three-sort.json) | Published nonfunctional but separated specification |
| [Bool fork](examples/bool-fork.json) | Published compatible but nonseparated specification |
| [Mixed choice](examples/mixed-choice.json) | A repair exists only by combining old and desired inputs |
| [Nontransitive relation](examples/nontransitive.json) | Detects an incorrect equivalence-closure implementation |
| Additional test fixtures | Multistage closure, inactive sorts, empty tables, orientation, and malformed evidence |

## Smallest uncovered table

The input example above is outside `Compatible` and already includes the
self-typed subsystem `0:0`, `(0,0,0)`. The failed ordered pair is

```text
old rule:     (0,1,0)
desired rule: (0,0,1)
missing rule: (0,1,1)
```

Both sorts are active and `Twin` is universal, so the codomain input cannot
change from 1 to 0. The missing rule is the exact obstruction to this
sufficient criterion. [Its certificate](../../results/compatible-screening/minimal-outside.json)
can be replayed with `verifier.py`.

Five total axiom/rule entries is minimal on two sorts. An outside-class
table must activate both sorts, requiring at least two axioms. It must have
different nonempty output profiles, requiring rules in at least two input
cells. With at most four entries, there are exactly two axioms (one per
source) and two rules in different cells. Such a table is functional and
therefore compatible, a contradiction. The displayed five-entry example
attains the lower bound.

The next research question is whether a missing repair can be realized by
an actual inhabited product with the sorting loss required by C085. This
tool neither constructs such a product nor rules it out.
