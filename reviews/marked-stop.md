# Review of substitution at one surviving argument

14 December 2026 · [Issue 103](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/103) · [C073](../research/claims/C073.md) · [Proof 1d98472](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/1d9847257bafd12eaeb7c61cfc7b9ddd3d18ecdf) · [Original rules](../research/problem.md)

**Verdict.** The expanded function-domain example of [Q041](../research/questions/Q041.md) is covered. The theorem assumes a specified reduct Πz:C.h z and [End P C](../formal/FrontierResearch/MarkedStopDomain.lean#L55-L74). The product-only test by itself does not supply these hypotheses in this proof. No conclusion about all pure type systems follows from the Ω example. [C072](../research/claims/C072.md) still covers a literally bare A in every specification at the exact assigned type.

## Independent readings

A mathematical reviewer first objected to exact projection on the assumption that G must be a reduct of Z. Different copies can contract differently. The objection is correct for that strengthening. In ★ let D₀ = (λs:★.★) ★, Z(z) = (λr:★.h z) z and h:★ → ★. In Z(D₀), contract only the last D₀ to get (λr:★.h D₀) ★. This still has R sort ★. Z has only itself and h z as reducts. Neither can produce that result by a uniform substitution. Instead take G(z) = (λr:★.h z) ★ and keep D₀ as the live argument. The second reading confirmed that this is all [project](../formal/FrontierResearch/MarkedStop.lean#L233-L251) requires. [Lean counterexample and incomparable paths](../formal/FrontierResearch/MarkedStopControl.lean#L89-L150)

The same reader checked the extension to an inserted lambda. For Z(z) = (λr:★.h z) (z ★) and I = λs:★.s, contract I ★. Keep G(z) = (λr:★.h z) ★. This works because the entire applied site disappears. It would be invalid to make the same replacement in h (z ★). [Boundary test](../formal/FrontierResearch/MarkedStopControl.lean#L81-L87)

A separate source reader checked the premise on the generic path Z(z) ↠ h z, application inversion, thinning under binders, the domain guard, maps and both typing conclusions. In particular, an arbitrary later parameter may have a product as its type. An ordinary argument at that product need not have sort ★. The proof transports its actual ordinary assignment. At a stop, inversion first supplies an unspecified R type. Only reflection or the rigid domain argument recovers what the application needs. No R subject reduction is used. The reader confirmed that [products](../formal/FrontierResearch/MarkedStopSubst.lean#L146-L158) handles all variable maps, list lengths, bare domains and head indices.

Both readers worked independently of the local replay. Neither found a remaining objection to the stated theorem. The [nested proposals](../notes/parallel-readings.md#lower-depth-recovery-for-a-computed-type) require further work.

## Verification

A clean local clone of proof revision 1d98472 passed at 01:44–01:46 UTC on 14 December. Its formal tree was `74f34854e9d67599c885d126a372f8dfdbf7e6d5`. The build reused the previous Lake cache for unchanged inputs. Kernel replay was fresh.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py
```

Lean 4.33.1 checked 2,130 exact axiom reports and replayed 343 local modules. Of 41 added declarations, eight use no axioms, 20 use only propext and Quot.sound, one uses Classical.choice and Quot.sound, and 12 use all three. The raw projection uses propext and Quot.sound. Substitution and context change use all three. [Exact inventory](../formal/audit.json)

The proof adds seven modules, one import and the audits. The [seven-node article](../output/pdf/seven-nodes.pdf) concerns the earlier results. The clean reproduction, public main revision and CI verdicts are recorded with [issue 103](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/103) and [the integration record](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/85). The E001 finite diagnostic remains separate.
