# Review of the marked induction

13 December 2026 · [C017](../research/claims/C017.md) · [Evidence and sources](../sources/README.md#binary-marks-and-the-normalizing-case)

## Independent proof reading

A proof reader reviewed [8ec4b82](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8ec4b82fa008b752b070ea1d663939d1f909d4df). They checked the distinction between one accessible decoration per ordinary judgment and normalization of every decoration. They traced the variable map, lifted substitution, the application join, the marked contraction and projection, and the descent into the chosen codomain under the actual binder. The reader found no objection to the proof under its stated assumption. The context induction and Repair.finish keep the final sorting in R. They emphasized that ordinary normalization of an individual erasure is insufficient.

An independent source reviewer inspected the rule and the first representation [1997fcb](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/1997fcb5e4053621e3043a96764a2f09850d13c2). They accepted the use of the actual introduction codomain and flagged a gap in an appeal to Figure 1 based only on the shape of keep. A partially applied fresh K is a raw subterm. The fact that a decoration projects to its erasure does not by itself show that every successor corresponds to an intrinsic marked step. The reader also listed typing and substitution obligations. The first reader checked the latter in Decoration and MarkedEP.

## Response

[50cefce](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/50cefcea172f560d0f94edba3bda568f895266a7) defines the separate binary syntax, typing, full contextual steps and equality. We proved injectivity of expansion and compatibility with substitution. Intrinsic.reflect identifies an intrinsic successor for every raw step from an expansion. Intrinsic.equality reflects both paths in a common-reduct cast. Intrinsic.parses lifts every complete HasK judgment to a binary one, including its context and type. This does not require typing incomplete prefixes. Strong normalization transfers to the expansion by induction over intrinsic accessibility. The checked conclusion now starts at the intrinsic hypothesis.

## Integrator readback

The outer induction is uniform in the ordinary context and assigned type. The inner induction uses recursion only on the conversion premise, which need not change the decoration. In the lambda case the proof uses the given product triple, even in multivalued systems. In application the domain join changes neither the function codomain nor the supplied argument. The resulting reduction under substitution is explicit. MarkChecks exercises a reducible stored codomain under two declarations and confirms that the raw diverging example can reach a normal sort. The example has no claim of a binary typing.

The final premise is stated using Intrinsic.Term, Moves, Equal and Typed. Compared to the pinned external definitions on the [source page](../sources/README.md#binary-marks-and-the-normalizing-case). Both use de Bruijn indices, lift both substitutions and renamings at binders, project the first branch and allow steps in either branch. Equal is the equivalence closure of Moves. Figure 1 requires the same conversion, product check at abstraction, and independent typing of each branch. A typing always gives a valid context by induction on its construction, and witnesses that its subject is legal. Thus the subject part of Theorem 5.3 supplies the premise. This last comparison and application are mathematical, with no import of that theorem into the standalone checker.

## Clean verification

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with a distinct output directory on each revision. Python 3.12.5 and Lean 4.33.1 on macOS arm64. Both runs used new source checkouts and installed runtimes, without reinstalling them.

- [14d4b64](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/14d4b64daa2e033fbbab1aaa5746d626bfb105ff). Before the intrinsic bridge, 35 infrastructure tests, all 179 exact declaration audits and kernel replay passed.
- [f7f6de3](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f7f6de3974a25aeca514633d4a966e1ec3af8804). After the bridge, 35 infrastructure tests, all 187 exact declaration audits and kernel replay passed. No experiments registered in either run. No external Lean build was run.

## Independent recheck

The reviewer who raised the saturation objection checked 50cefce against the published [E4 source](https://github.com/FrancisRVillatoro/pts-k-normalization/tree/9aca8e11d14c05584b8c284cbf08e9cdfd140310/E4). They accepted the intrinsic syntax, both branches of the reduction relation, the common-reduct conversion, parsing of whole judgments and transfer by reflection. They found their earlier objection resolved. They confirmed that the published strong normalization statement covers the local subject-only hypothesis.

The reviewer retained one qualification. A single end-to-end Lean proof from system-wide weak normalization would require connecting the two independently defined calculi and importing the external normalization proof. Their package uses Lean 4.34.1. The standalone build uses Lean 4.33.1. The local theorem therefore starts from Intrinsic.Normalizes explicitly. C017 credits the cited external theorem for the paper corollary.
