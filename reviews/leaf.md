# Review of the stronger rule condition

13 December 2026 · [Issue 73](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/73) · [Proof source](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/725799a2a4eca2aa3446e05a37743de1e1f8dda9) · [Statement and argument](../research/claims/C048.md) · [Original proof](inert-model.md)

## Scope and changes

In [the problem](../research/problem.md) the ordinary input uses the sorted target in conversion. The conclusion used in C048 is historical. The final expansion, if necessary, checks the requested type in R and takes its reduct as the available assignment. The [printed replacement](../research/claims/C001.md) still fails.

- The comparison in [Leaf](../formal/FrontierResearch/InertModel/Leaf.lean#L19-L89) does not require a typing of the actual subject. It uses R generation for a *response*. Subject reduction is applied in D to the assigned type. A product at an arbitrary safe sort can have non-neutral members. Only a non-result sort yields the neutrality argument.
- At a product both directions use the same binder in the abstract context. Candidate agreement is pointwise in a world for safely sorted representatives of a convertible type. Nothing asserts equality of the raw expressions or invariance of the evaluator under arbitrary conversion.
- The new guard in [Relation](../formal/FrontierResearch/InertModel/Relation.lean#L33-L53) refers to existence in the chosen future. It excludes a call at a persistent safe representative. Changes in the internal operator mean that the old proof of the equation should be read at its [reviewed version](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/0a65950090c1bc82af386dcdef580ebc0370f063/formal/FrontierResearch/InertModel). The public theorem for Q034 keeps its original statement. Its current proof is a corollary.
- Rechecked the fresh variable at the common product, both candidate directions, the special case of a literal sort, the call exclusion at a marked sort, finite support and lifting. The unchanged comparison, fundamental induction, the old four-sort example and Q042 corollary all compile with the stronger result. The new five-sort example rules out syntactic uniqueness and a vacuous sufficient condition. Its variable forces the last expansion. Failure of the graph test on the one-sort diagonal proves no failure of postponement.

## Reproduction

At `725799a2a4eca2aa3446e05a37743de1e1f8dda9` run from the repository root with Python 3.12, Lean 4.33.1 and a new output directory.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-leaf)/check"
```

The clean source run passed the research gate, 38 tests and formal checks. The fresh kernel replay covered 182 local modules via FrontierResearch. All 507 source hashes in the receipt matched. E001 exactly reproduced the committed UNKNOWN output, so the combined status was INCONCLUSIVE. No completeness inference uses this search.

All 1,173 earlier named axiom sets remained identical, including 106 in the model. Of the 28 new checks seven need no axioms, thirteen use propext and Quot.sound, and eight including the main result also use Classical.choice. See the [exact inventory](../formal/audit.json) and [print commands](../formal/AxiomAudit.lean). SHA-256 for the proof snapshot follows.

```text
9e4e7b6447ce457013ee69e8fde7b61f84de380966f3f3b863625ffd46e72040  formal/FrontierResearch/InertModel/Leaf.lean
b0e46f0f9d3f7f6e251ddfe11d11a916c5423253da83d04c833964ec8ba1b51a  formal/FrontierResearch/InertModel/Quiet.lean
b49c3c9a03484d79c625986cff075103dce88e815c9c908c55bcbedda3e12c15  formal/audit.json
5ccd6c4231e52d76bad29063559d729d9a92a205ce0c8cf5ec9ff6f44c828b44  formal/AxiomAudit.lean
```

## Independent source and Lean reading

A separate read-only reviewer compared 725799a with 0a65950, the original sheet, the [two definitions](../formal/FrontierResearch/Rules.lean#L87-L100) and the proof. They accepted the distinction between Printed and Final, the response argument at arbitrary subjects, comparison under the binder, fresh-variable transfer, exclusion at marked sorts, support, and controls. They found no material soundness gap. They checked the source of the audit and did no independent build. They flagged the missing guide updates at the proof commit. These follow in the documentation commit.

Two details of the response needed correction. The reviewer wrote “new B” next to the correct formula B ↠ A. On the [printed sheet](https://tlca.di.unito.it/opltlca/problem23.pdf), the premise is m:B and the conclusion m:A, so B is the **old** assignment. The comparison by cases is at [lines 52–89](../formal/FrontierResearch/InertModel/Leaf.lean#L52-L89), while [lines 105–127](../formal/FrontierResearch/InertModel/Leaf.lean#L105-L127) derive agreement, product decomposition and instantiation. Neither correction changes the theorem.
