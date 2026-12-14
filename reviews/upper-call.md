# Review of upper lambdas at a literal return

14 December 2026 · [A135](../research/approaches/A135.md) · [C109](../research/claims/C109.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

1. [Expansion](../formal/FrontierResearch/UpperCallExpansion.lean) starts in an R-valid target. For the identity substitution, validity supplies sorted variable assignments. Both reductions go from the R witness to the D input. At application the expanded product, function and argument are coordinated before substitution, and the returned assignment has an R sort. No reduction of a typed subject is used to infer R typing.
2. [Front](../formal/FrontierResearch/UpperCallEnv.lean) includes a separate universal handling premise for the product. The proof uses the formation inductions in Plus. Ordinary typing of mapped variables suffices for D transport. Safety against upper lists is exactly what is needed on a new lower argument. The identity map yields EP through the proved criterion in Functions, with no closure assumption on U.
3. At [extraction](../formal/FrontierResearch/UpperCallExtract.lean), the two endpoints of the first clash expose lambdas. Handling of the product gives an R sort below the assignment of the exposed head. The argument changes by ordinary conversion. The actual in Slot is upper. Exact R typing there is required of the head, not of the actual at the unreduced A. The endpoint of a lower list may lack a D sort. Only its canonical representative is expanded.
4. [Body reduction](../formal/FrontierResearch/UpperCallShape.lean) uses reflection of parallel reduction through renaming to keep the recovered arguments in the original prefix. In [the tester](../formal/FrontierResearch/UpperCallTester.lean) the new variable handles arbitrary upper lists at the recovered domain, including all renamings allowed by C037. It is legitimate to convert the list back to the previous product. The nonempty case needs the lower input only at its given assignment, with subsequent conversion of its test. The new tester is the first lambda in Direct. The second is the weakened original function.
5. [Projection](../formal/FrontierResearch/UpperCallLoss.lean) first inverts the unreplaced k and then discharges its declaration on the argument judgment. This rules out every assignment along the failed request. The immediate contractum is R-typed and loss is existential over later requests. [The converse](../formal/FrontierResearch/UpperCallFinal.lean) needs neither the mixed rules nor failure at all assignments. Ω⁺ uses reflection through HeadCall.Test. The result makes no inference from a witness in Ω⁺ to a witness in ★.

## Independent review

A route review specifically tested the literal-assignment case, the need for synchronized expansion of the product in application, and the change of annotation in an empty test. A separate read-only review of all UpperCall modules found no gap in the final construction. It confirmed the scopes of the three equivalences, direction of the two expansion reductions, use of the separate product hypothesis and strength of permanent loss. Neither review assumed that EP fails.

## Verification

Proof commit `e6dc10a32d0aa1a3bfc971724431c4d7fcfb36d6`, formal tree `03ff469f4183a989d7d21a4917a83def5582bc27`. The single-worker Lean 4.33.1 umbrella build passed. Of 65 new theorem audits, 11 use no axioms, 45 use propext and Quot.sound, and nine additionally use Classical.choice.

`python3.12 scripts/check_formal.py` passed with 4,567 audited declarations and fresh kernel replay of 739 local modules. Registry build and validation passed. All 38 infrastructure tests passed via `python3.12 scripts/check.py` on Python 3.12.4. The issue separately records reproduction of the committed revision.
