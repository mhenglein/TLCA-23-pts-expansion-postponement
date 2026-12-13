# Typed substitution and a fresh argument

13 December 2026 · [Claim C012](../research/claims/C012.md) · [Lean](../formal/FrontierResearch/Erasure.lean) · [Revision 6312dcc](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6312dccd9182f0058bee758881b7c04f4e6b70be)

## Integrator readback

Paths.inst requires a D typing for the moved source and for the image at the exact newest declaration. No operation drops a free variable from a path. The proof discharges the fresh z using the original ordinary argument. This argument might not have its annotated type in R. The proof of original uses product inversion after conversion. Source typing of every use of inst is present, including the weakened term in discharge. Compatibility uses the original binder context.

The proof of erase splits paths by their last application to z. Before that application contracts the argument is a variable and cannot reduce. A reduct of the old term cannot have it as a last argument, by pullback of parallel steps along the shift. For the binary probe rootLam also handles reductions in the two components before the inner contraction. This makes no assumption about the order of β steps.

Products is a separate condition on R. The passage from cofinality on D to historical EP uses the D typing of the original codomain via soundness. Only then does the proof use Products to get an R product at the selected codomain. The final expansion and its sort are obtained through Repair.sufficient. For necessity ordinary subject reduction suffices for the unrestricted relation. This review does not establish Products independently.

## Reproduction

Clean committed checkout 6312dccd9182f0058bee758881b7c04f4e6b70be, macOS arm64, Python 3.12.5, Lean 4.33.1. Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output <fresh-directory>`. PASS for 35 infrastructure tests, all 91 exact declaration audits and kernel replay. No experiments registered. Control.input uses no axioms and the other twelve new audit entries use exactly propext and Quot.sound. The checker uses the installed runtimes.

## Independent checks

An independent attack questioned whether a new product rule can be avoided when f is a variable accepting two arguments. That objection applies to the variable-headed test. Its tentative six-sort example identified b and its type with q but provided only q:t. The formal control instead uses a self-typed o and the sole rule (o,o,i). The impossibility of any two successive arguments holds even with ordinary conversion. The control does not assert a failure of EP.

After checking the proof at 6312dcc the first reader withdrew the six-sort sketch and confirmed that the unused-binder probe reuses the same rule twice. The extra assumption belongs to the variable-headed alternative. The reader confirmed the two-sort control and the separate outstanding Products condition. The proof does not show that Repeats is logically necessary for every specification individually.

A separate reader inspected the pinned proof, including generation under conversion, the shift invariant in fresh, the domain join in original, both applications of the newest-variable law, the use of Repeats in family, the flat boundary and both directions of criterion. They found no gap. They emphasized that the result has no axiom transporting paths along arbitrary changes of context and that cofinality is only requested on D-typed sources. These qualifications are in the claim. No unresolved dissent.
