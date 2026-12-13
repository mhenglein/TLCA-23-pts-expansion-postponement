# Review of typing after one substitution

13 December 2026 · [issue 41](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/41) · [Lean revision 39c6888](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/39c68889d85f75c5092a2caa074127223f4e1090) over 7dfaad4 · [C029](../research/claims/C029.md)

## Integrator readback

The new condition requires an actual directed reduct of the substituted body. A convertible term would be too weak since the original application is already typed. The output type is existential without any comparison. The variable judgment under the binder supplies the needed context validity even without a rule admitting abstraction. In the necessity proof conversion occurs in D. In the sufficiency proof reductions align the application domains in R.

WeakHead.Sim deliberately does not preserve convertibility. Its use ends at obtaining ToPi. The separate projection argument on a head step crosses each parallel round and uses parallel substitution even when an argument is copied. The finish induction is on a finite head path. It quantifies over all reducts of its starting point. No estimate of a shortest path enters. The extra public lemma in SortPaths uses the existing private shape theorem. None of the earlier proofs change.

The strict example retains a further argument after a real mismatch. The second example checks two distinct nonconvertible function types and both actual result sorts. The third rules out continuing the head path below a product. RootSubst.Bad is conditional. Neither it nor the failed attempts give an instance.

## Independent review and attempts

A read-only review of 39c6888 independently checked the original rule convention, simulation, residual step, induction, agreement of domains, controls, quantifiers and tuple order in the two directions of the obstruction. The reader reported no proof gap. They stressed the distinction between the universal theorem and the two specific pointwise corollaries. They requested the earlier jiamo source comparison and the claim, question, review and ledger updates. These are included in this integration.

The separate substitution attempt exposed the missing sorting after joining body types. The proposed shortcut via C025 would require typing the immediate contractum of K. The existential test can take arbitrary further steps, so it does not itself give that requirement. The [source comparison](../sources/README.md#recovering-a-typing-after-one-substitution) also records the cube restriction in the earlier formal results.

A negative attack tested a function accepting a variable of unknown type X. Providing an adapter u:X → (★ → ★) lets one write (u h) ★ without ever forcing h itself to take an argument. The investigator suggested that an infinite construction would require a fixed point. We have no general proof of that claim. C023 treats one particular type equation. This remains a limitation of the approach.

## Verification

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` on clean 39c68889d85f75c5092a2caa074127223f4e1090 with isolated scratch and report directories. Python 3.12.5, Lean 4.33.1 and macOS 15.7.9 arm64. The 35 infrastructure tests, 511 exact axiom audits and kernel replay passed. No experiments were registered. The existing installed toolchain was used.

Of 27 added audits, WeakHead.Step.red, HeadCall.forget, RootSubst.refute and HeadCallTest.stopped are axiom-free. Nineteen use propext and Quot.sound. HeadCall.universal, HeadCall.belowCriterion, RootSubst.universal and RootSubst.failure also use Classical.choice. Arbitrary equality in the universe transfer and classical negative extraction are separate from the raw reduction argument.
