# Review of the normal domain and the rule condition

13 December 2026 · [C051](../research/claims/C051.md) · [#81](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/81) · [Original branch proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/54dc8a303cd605a8dcfb2b56e50fd0fc2713152c)

## Independent readings

The [finite-obstruction investigation](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/76) proposed the normal expression and the extensions argument. The lead implemented these by derivation induction, allowed the alternative in C050 and generalized the partial column to all non-inert sorts. The separate fork claim from that investigation is outside C051.

A mathematical reader who had opened no Lean accepted the C050 fallback and challenged four steps. We retained those objections as checks.

1. **Dependent codomain.** Changing the source declaration would require an unjustified transport theorem. Instead the induction takes any valid destination. In the second recursive call only that destination changes. The source is still the original extended context. [Product branch](../formal/FrontierResearch/NormalDomain.lean#L92-L118)
2. **Removing fresh variables.** The reader requested a typed substitution eliminating the declarations. Such a substitution need not exist. [Thin.drop](../formal/FrontierResearch/Thin.lean#L118-L131) needs only a path from a weakened expression and an R-valid shorter context. It lowers the assignment too. This suffices at every use, including when an introduced type has no inhabitant in the shorter context.
3. **All assignments.** Normality of one answer would be insufficient. [PairWitness.answer](../formal/FrontierResearch/PairWitness/Principal.lean#L46-L84) first factors every answer through the exposed product body and removes f. Normality then identifies the sorted expression. Variable inversion provides the path needed for each successive removal. [Construction](../formal/FrontierResearch/NormalDomain.lean#L131-L180)
4. **Coverage.** The trigger refers only to finite inductive signature relations. [Movement](../formal/FrontierResearch/DomainTable.lean#L30-L80) handles inert domains by the R variable map, inert bodies by ordinary conversion and restoration, and the other cases by two entries. The [fresh extension](../formal/FrontierResearch/DomainTable.lean#L96-L123) supplies the q entry. There is no r entry. No rule returns r or accepts r as its second input.

A separate reader compared the rules, equivalences, trigger, transfer and examples to the Lean sources at 54dc8a3. No mismatch found. The reader emphasized that the normal expression need not be convertible to the domain, and non-inertness is a negation. Obtaining a reachable active sort from that negation uses classical logic. The implication in the two-sort example assumes Pair. A path is not an inhabited obstruction. These qualifications stand. [Historical and printed judgments](../formal/FrontierResearch/Rules.lean#L76-L93) · [Pair](../formal/FrontierResearch/Pair.lean#L9-L15) · [H and S](../formal/FrontierResearch/ProductHead.lean#L10-L18)

## Checks

Lean 4.33.1, Python 3.12.5. Built the three modules, checked all 24 added declarations individually, then ran the clean reproduction on [a9daaa6ce2aa062c7f44db8d067e3ed29b484de1](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a9daaa6ce2aa062c7f44db8d067e3ed29b484de1).

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/TLCA-23-normal-domain"
```

Infrastructure and gate PASS, 38 tests. Formal PASS, 1,240 exact axiom sets, fresh replay of 188 modules. All 526 source hashes matched, including 193 formal inputs. [Inventory](../formal/audit.json) for the 24 additions gives nine with no axioms, one with propext, five with propext and Quot.sound and nine also using Classical.choice. The independent [E001](../results/pair-witness/probe.json) output matched byte for byte. It remains UNKNOWN and the combined research status remains INCONCLUSIVE.

| Input in formal/FrontierResearch | SHA-256 |
|---|---|
| NormalDomain.lean | b898a0336f8e3208acd61bac8465ddb2b551df08f8728da6bbee7ec3c5410612 |
| DomainTable.lean | a46dbc96e94e32579a880bd43afbca96e4842c8daa2a1b94d596da291b335e51 |
| DomainTest.lean | 9fa1b4876170008abdf9e277e7ce31ecd4c2dc94bbdf4383290ab626db5f2e61 |

The controls exercise product formation at different outputs, strictness over C050, loss of the new condition after deleting one rule and a normal reduct that adds a sort. None is an instance of failure of historical EP.
