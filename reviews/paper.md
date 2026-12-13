# First reading of One codomain for two premises

13 December 2026. A fresh Codex reader examined the original statement and then the four pages in b8d9fc0 without opening Lean. They reconstructed the variable example, the domain join in application, the abstraction requirement and the converse by inversion. They found no circularity and did not infer a general solution.

The reader identified five obligations to check against the formalization. The integrator verified insertion below a binder (Regular.below), lambda inversion across weakening (Repair.generation), simultaneous substitution for both modes (Regular.transport), decomposition of product paths (Red.pi_inv), and ordinary correctness of types (Regular.regular). There is no unrestricted exchange of dependent declarations. Only insertion of a well-formed declaration is needed.

All four pages were rendered and inspected. We corrected collapsed formula spacing before review. The PDF contains twelve links. We matched every local source target and declaration line against the pinned Git revision. The external sheet was retrieved directly. The clean-checkout run at b8d9fc0 passed 35 infrastructure tests and replayed the modules covering eight audited declarations, with no experiments registered. No claim of priority.
