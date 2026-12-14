# Independent review of sort recovery

14 December 2026 · [Issue 126](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/126) · base `fdbe9c2b93e328f01f819db24cb8c1fcd7d70568`

## Result and scope

**Mathematical and source readback: PASS.** An independent reader checked
[Recovery.lean](../supplements/sort-recovery/Recovery.lean),
[Examples.lean](../supplements/sort-recovery/Examples.lean), and
[ReflectionBoundary.lean](../supplements/sort-recovery/ReflectionBoundary.lean),
including the imported definitions and generation lemmas. No unresolved
mathematical objection was found. The reader did not edit those proof files or
run a duplicate Lean build.

This is a new sufficient condition for recovering ordinary assignments on
subjects that already have an R typing. It excludes the `Conflict` alternative
of the existing failure criterion. The three-sort control lies outside the
earlier `Compatible` criterion and fails both semantic `Reforms` and exact
erased-type `Reflects`. It is not a proof or counterexample for unrestricted
historical EP.

## Statements and quantifiers

The new hypothesis is

```text
AxStable P := forall p q s, Joint P p q -> Ax(p,s) -> Ax(q,s).
```

Here `Joint` is exactly the inductive relation from
[SortPaths.lean](../formal/FrontierResearch/SortPaths.lean): diagonal pairs,
pairs of outputs of a shared axiom source, and pairs of product-rule outputs
whose two input pairs are already joint. It is an upper bound derived from the
specification; diagonal pairs need not be inhabited. The new proof does not
replace it with a transitive closure or assume that every related pair has a
typing witness. Symmetry of the construction gives the reverse instance of
the ordered axiom-preservation condition.

The specification can have any sort type and arbitrary axiom and rule
relations. Finiteness, functionality, total product availability, and
normalization are not hypotheses. The context is arbitrary and remains
literally the same in both premises and the conclusion. The subject also
remains literally the same, including annotations and variables.

The two principal statements are:

```text
AxStable P -> R P Gamma m T -> D P Gamma m (sort q)
           -> R P Gamma m (sort q)

AxStable P -> R P Gamma m T -> D P Gamma m U
           -> exists V, Red U V and R P Gamma m V.
```

The first source assignment `T` is arbitrary. It need not be a literal sort,
and no R sorting of `T` is required. The target `U` in the second statement is
arbitrary as well. The existence of an initial R typing of `m` remains an
essential explicit premise. The general theorem therefore does not assert
ordinary-to-R typability or the uniform `Repair.Everywhere` property.

The `ofFunctional` proof checks that a functional specification makes every
`Joint` pair equal, by induction over all three constructors. This implies
`AxStable` without an additional assumption.

## The comparison proof

The independent reader reconstructed the induction over all five term
constructors. Its strengthened invariant is essential: either the old and
ordinary assignments convert, or the old R assignment is a literal chain of
products ending in a sort, and an alternative R assignment keeps every domain
of that chain unchanged while replacing its terminal sort by a joint sort.
The alternative converts to the ordinary assignment.

`Tail.sub` covers arbitrary substitution, including substitution beneath
binders. `Tail.red` copies reductions of every domain and codomain to the
other chain. Neither operation invokes subject reduction in R. `Tail.form`
preserves the exact formation sort of the chain: the terminal axiom is
transported by `AxStable`, and every outer product uses its original rule and
domain typing. There is no unproved product-rule monotonicity assumption.

The subject induction was checked as follows:

- Variables use uniqueness of the declaration lookup and ordinary generation.
- Sorts reuse the target axiom in the R-valid context supplied by the existing
  R derivation.
- Products apply the induction hypotheses to the actual domain and codomain
  at the sorts required by the target ordinary product rule. The codomain is
  checked under the same literal domain annotation. The target product rule
  is then available without inventing a new rule triple.
- Lambdas use `Repair.generation`, which retains the actual annotation and
  the sorted introduction product before later type reductions. `Tail.form`
  supplies the replacement introduction product, and `Compare.change`
  propagates the later reductions of the assigned type.
- Applications retain the original R argument. In the nonconvertible case,
  the alternative function type has exactly its original R domain, so that
  argument still applies. Product-conversion injectivity and substitution
  compare the codomains with the ordinary assignment. No R typing at the
  ordinary function's possibly different domain is assumed.

`Compare.ends` gives the exact sort result when the initial assignment is
already a sort. `exactSort` removes this restriction using the existing
`ProductHead.someSort`. That imported theorem uses uniqueness after erasure
to the one-sort system and pullback of an untyped reduction to recover the
outer shape of the assignment. It does not assume `Reforms P` or
`Collapse.Reflects P`. Consequently the new theorem does not depend
circularly on either semantic property refuted by the control.

For `infer`, raw beta confluence joins the available R assignment and the
ordinary target. The two resulting paths have the correct directions:
`U` reduces to the returned type, and the existing R assignment reduces to
that same type. Only reduction of an assigned type is used to build the
returned R derivation.

## Consequence for the existing failure criterion

The source retains the definitions of `Conflict`, `Gone`, and `AtLambda` from
[LambdaInputCriterion.lean](../formal/FrontierResearch/LambdaInputCriterion.lean).
For any natural-number context threshold `lo`, a `Conflict` contains both
an R sorting and a different ordinary sorting of the same product, together
with failure of the latter R sorting at every reduct. `exactSort` contradicts
that last condition at the reflexive reduct. This argument does not need to
strengthen or discard the other premises of `Conflict`.

The pre-existing equivalence then gives, for every `lo`,

```text
AxStable P -> (not EP P <-> Gone P lo or AtLambda P lo).
```

Neither remaining alternative is ruled out. Conditional inference alone
does not provide the independently R-sorted target required by a final
historical expansion. The review found no claim that this missing premise
or the missing initial R typing has been supplied in general.

## Strict control and limits

Write `z`, `o`, and `t` as 0, 1, and 2. The new control has exactly

```text
Ax = {00, 10, 22}
Ru = {000, 001, 010, 212}.
```

Its joint relation is `{0,1} x {0,1}` together with `(2,2)`: `side` excludes
crossing between 2 and the other labels, while `jointZO`, `jointOZ`, and the
diagonal constructors supply the remaining pairs. The outgoing axiom sets
of 0 and 1 agree, establishing stability. This uses the full relation and
not merely a selected pair.

The rule tests are genuinely stricter in different directions. For this
table the ordered pair `010 -> 001` in `Compatible` would require the absent
rule `011`. `SortTransfer.Safe` and `PairedFit.Guard` would require a rule
`20*` because `212` is present. The proofs exhibit the relevant `Twin`,
active sort, route, and path, rather than treating missing rules alone as
evidence. Conversely, the existing CloudPilot23 table satisfies
`Compatible` but fails `AxStable`. Thus the two sufficient conditions are
incomparable, not a claimed implication from one to the other.

All semantic witnesses are inhabited. Let

```text
T = Pi x:0. 0
I = lambda x:0. x
E = I T.
```

In every R-valid context, `T` has R sorts 0 and 1, `I` has R type `T`,
`E` has R sort 0, and `Pi y:2. T` has R sort 2. Also `E` reduces to `T`.
The last formation uses the cross-component rule `212`; the example does
not hide that rule in an uninhabited part of the signature.

`noOrdinaryOne` proves that `E` has no ordinary sort 1 in any context.
Ordinary application generation and `Slot.identityType` force the
instantiated result assignment to convert to sort 0. Sort-conversion
injectivity then contradicts the proposed assignment at sort 1. This
rules out arbitrary ordinary derivations, including conversions, rather
than reporting a bounded search failure.

For `notReforms`, the formed product is `Pi y:2. T`. Under that same binder,
`I` has ordinary type `E` by conversion from `T`, using the actual sorting
of `E` and the path `E -> T`. Reformation would sort `Pi y:2. E`.
Generation forces input sorts 2 and 1 because the only applicable rule is
`212`, contradicting `noOrdinaryOne`. All premises of the imported
`Uniqueness.Reforms` definition were checked.

The same terms provide a concrete limit on the new theorem: a reduct can
have an additional sort that its source lacks even in D. Recovery therefore
cannot replace its same-subject ordinary premise by a sorting of a reduct,
or of an arbitrary convertible subject.

## Exact erasure does not explain the new class

`ReflectionBoundary` strengthens the semantic separation to
`not Collapse.Reflects table`. Its context is `[E]`, and its subject is
`lambda x:2. y`, represented by `lam (sort t) (var 1)`. The source R typing
uses the outer variable's reduction of its assigned type from `E` to `T`,
and the independently formed product `Pi x:2. T`.

After erasure, a separate R derivation keeps the variable's unreduced
assignment and forms `Pi x:star. erase E`. Both the declaration and binder
are sorted in the actual contexts used by this derivation.

The negative proof quantifies over every original R assignment `V` with
that exact erased image. Lambda generation supplies its introduction
codomain `C`, the formation of `Pi x:2. C`, and any later reduction of this
assigned product. `Pair.varInv` gives `E ->* C` from the exact outer-variable
lookup. The normality of `I` and `T` and `Root.fromApp` show that every such
`C` is either `E` or `T`.

The `E` case contradicts the required product formation. In the `T` case,
the codomain remains `T` through all later type reductions, and its erasure
has a product constructor while `erase E` has an application constructor.
Exact equality is impossible. The `noImage` theorem does not even require
conversion of `V` to the original assignment, so it covers every preimage
allowed by `Reflects`. Closedness of `E`, `I`, and `T` justifies the displayed
lookups and weakenings without changing their syntax.

## Validation evidence

The reviewed proof-source hashes are:

| File | SHA-256 |
| --- | --- |
| `Recovery.lean` | `561f61cc2ad7732cf4b777e9b142a36dacea30d86cb525a73e263dfc6af0cec1` |
| `Examples.lean` | `b3ae16179b7f30e66ce86dc4b9889e8975fb7c962574c6ffb697d44e9b060005` |
| `ReflectionBoundary.lean` | `b31577611aac0a6c0b77066b4f19e2ee375f0f2d5e26bc9d6514bf0e5c03ee96` |

| Check | Status | Evidence scope |
| --- | --- | --- |
| Independent ordinary and source proof review | PASS | All three files at the hashes above, including imported hypotheses and both semantic counterexamples |
| Initial Lean elaboration | PASS | Authors reported each file compiled on its first invocation with pinned Lean 4.33.1, exit 0, no warnings |
| Fresh standalone compilation, complete new-declaration axiom audit, and fresh kernel replay | PASS | Toolchain worker's isolated run completed successfully; this reader checked the final log and rechecked the proof-source hashes |
| Full repository checks and clean committed reproduction | NOT RUN by this reader | Integrator-owned gates; standalone supplement validation must not be described as an all-repository run |

The completed [standalone replay](../supplements/sort-recovery/replay.sh)
used Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and an empty temporary library.
It compiled 147 project modules, checked that the actual compiled import
header covered all 147, and audited all 99 declarations in the three new
modules: 29 in `Recovery`, 58 in `Examples`, and 12 in
`ReflectionBoundary`. The inventory includes private and generated
declarations. Only `propext`, `Quot.sound`, and `Classical.choice` were
permitted, with each declaration's transitive dependencies inspected.
An independent unused-private-axiom canary was rejected by this audit.

`leanchecker --fresh -v ReflectionBoundary` completed successfully; the
combined run reported PASS after 99.25 seconds with no warnings or errors.
The inspected `fresh-replay.log` has SHA-256
`93b9d2a764cf51ce8e8604d5d09ffe9bb70483a53dd218f349e223cd66c0b02d`.
This evidence covers the frozen uncommitted proof sources at the hashes
above, based on the stated revision. It is distinct from the integrator's
subsequent reproduction in a clean committed checkout.

The integrator subsequently ran `python3 scripts/check.py`: all 38
repository tests, registry and index checks, and local-link checks passed.
Before committing, the isolated contribution branch was advanced to
published main `6757ba785b558286b4268f26b81c0938ccb40c96` without changing
any of the 147 proof dependencies. Clean committed reproduction is
reported separately with its exact revision in the issue handoff.

The immediate remaining mathematical question is whether either `Gone` or
`AtLambda` can occur under `AxStable`. A positive solution for all such
specifications would still require an argument supplying the currently
missing existence or persistence of R typings.
