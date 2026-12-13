# Review of the direct-call criterion

13 December 2026. The independent Codex reviewer read Root.lean at f9701a2. They checked that Calls quantifies over every assigned type and every path after the first root contraction, with a fixed context. Necessity uses soundness and ordinary subject reduction.

For sufficiency the reviewer checked the first-root split including a head exposed by reduction, the lifting of the variable environment at dependent binders, the product witnesses and the joins in application. The direct-call hypothesis is used only on a syntactic lambda application after its components have been retyped. They verified that narrow contexts provide the required environment for the earlier application criterion.

No defect found. The reviewer stressed that Calls remains an open hypothesis. The path-length example in A009 is a later illustrative check, outside the Lean proof and this review.
