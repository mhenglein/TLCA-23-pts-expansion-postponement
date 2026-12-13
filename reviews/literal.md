# Review of the printed-rule witness

13 December 2026. A second Codex reader inspected the proof files committed in b4ea24d, separately from the prior-source check. The reader initially read a left arrow in TLCA. They withdrew that reading after checking the enlarged PDF. Poll's rendered rule sorts the new type and runs the reduction in reverse.

The reader checked mode guards, β under binders and annotations, de Bruijn shifting, both final rules and the witness. In particular, weakening cannot introduce index zero. The negative proof covers every finite reduction-only derivation in the specified context. The positive control checks both premises without expansion. No outstanding objection to C001. The witness does not resolve historical EP.

Local Lean 4.33.1 audit and kernel replay passed for Rules.printed_iff, singleton and separation. All three axiom sets are empty. This review covers the rule comparison only.
