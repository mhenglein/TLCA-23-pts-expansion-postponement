# Review of alternating product rules with arbitrary axioms

13 December 2026 · [Issue 46](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/46) · [Lean revision 45a9809](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/45a9809915e49832e19248f21d802702125ff504) over c0c6d46 · [C034](../research/claims/C034.md)

## Integrator readback

The theorem quantifies over any specification and any function from its sorts to Bool satisfying the product condition. It uses the historical direction. No constraint on the axiom relation remains. A tree may have no typing. TreeGap.restrict depends on its normality and stability alone. The domain induction makes the argument's test against L work against U in every admissible future context. The codomain induction handles the rest of the original list.

The Shape relation keeps a subject at each binder. In the case of two products assigned to a function it either gives convertible codomains or a path of the function to a lambda. The application proof substitutes the chosen argument in that lambda. The tree is closed even when the reduced subject was open. RuleColour uses the actual typing of a common reduct, so two ordinary sortings can differ on every intermediate type. At an endpoint alone the tree argument forces uniqueness of colour.

Both the use of G:b at one lambda and G:a at the other are R derivations. The unrestricted product table in the negative example is a different system. The theorem about trees at conflicting colours fails there. That example is not a failure of EP.

## Independent readings

A mathematical reader reconstructed C034 and the C033 dependency without opening Lean. They checked the tree induction, order of the application argument, opposite colours and arbitrary axiom pairs. They requested explicit conversion of each application codomain and justification that a domain representative fixes the argument endpoint's colour. Sections 4 and 5 now include these steps.

A separate reviewer checked the original directions, Lean definitions, conditions, imported graph criterion, new modules, controls and audit inventory at 45a9809. They found no logical gap and requested the distinction between the printed and historical directions remain explicit. It is included in the statement of C034. The printed replacement fails. The historical conclusion allows a genuine expansion and its universal truth is unresolved. No outstanding objection to the formal result.

## Reproduction and earlier comparison

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` on the clean revision above using isolated scratch and output. All 35 repository tests, 677 exact axiom audits and kernel replay passed with Lean 4.33.1, Python 3.12.5 and macOS 15.7.9 arm64. Both the infrastructure and formal gates passed. No experiments were registered.

Seven controls use no axioms. The four TreeGap theorems, ColourConflict.tree and RuleColour.advance use propext and Quot.sound. The four other RuleColour theorems and ColourConflictTest.ep also use Classical.choice. The original C033 statement and its audit sets are unchanged. Its earlier comparison now follows from SortPaths.joint by induction, removing a duplicate comparison proof. The full replay includes the original theorem and examples. [Original implementation](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e6bca4078665e1af9a71b18d39708be737116dca/formal/FrontierResearch/SortColour.lean) · [Current comparison](../formal/FrontierResearch/SortColour.lean#L17-L26)
