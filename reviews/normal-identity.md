# Review of a seven-node test for sorted subjects

14 December 2026 · [Issue 99](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/99) · [C070](../research/claims/C070.md) · [Proof 02f263d](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/02f263d30959b4d0aa35088cb17af4de2dcb1cd9)

The mathematical reader reconstructed the identity application by reducing its input only. They checked the extension by y:T, the normal size and the one-sort scope. They flagged a converse that would need more hypotheses. A typing of the lambda alone need not directly supply a type to which this particular k can be applied. [The proof](../formal/FrontierResearch/NormalIdentity.lean#L65-L87) only extracts a lambda typing. It uses the earlier restricted test to get EP.

The annotation may mention g but cannot depend on the later k or d. The necessary input is sorted in R. The output need only be typable. The [control](../formal/FrontierResearch/NormalIdentityControl.lean) refutes exact matching of the argument with I as a necessary step. No claim that all identity contractions preserve R types is needed. Compare the [separate identity in a changed specification](../output/pdf/closed-identity.pdf).

[Joint release evidence](seven-checks.md)
