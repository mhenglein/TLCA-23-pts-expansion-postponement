"""The marked proof with declarations pinned to the exact checked formal revision."""
from layout import end, eq, gray, link, page, proof, section, setup, text as paragraph, title

c, repo, sources = setup("stored-codomain.pdf", "Keeping the codomain under the binder",
                         "f7f6de3974a25aeca514633d4a966e1ec3af8804")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://doi.org/10.1017/S095679689700292X"
v1 = "https://hexagonmath.org/pdf/2612.00215v1"


def text(s):
    paragraph(s, size=12, leading=14.95, gap=6)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "Theorem and example")
title("Keeping the codomain under the binder")
text("Suppose an ordinary proof types λx:A.b at Πx:A.B. To postpone expansions, we may have to type b at a reduct C of B. We then need a new proof that Πx:A.C is a type. Induction on b gives no such proof. Even B can be larger than b.")
text("We store B next to b in an auxiliary calculus. The needed C can then be reached by reducing a proper part of the stored term. This gives an induction that accounts for both premises of abstraction.")
section("Theorem   /   Binary marks suffice")
text("Fix any pure type specification. In the ordinary system allow a binary mark keep(m,n), with the type of m whenever m and n are independently typable in the same context. It projects to m. Allow reduction in both branches and include projection in conversion.")
text("If every typed subject in this marked system strongly normalizes, the original specification has historical expansion postponement (EP). Our standalone Lean theorem proves this implication.")
section("Corollary   /   The weakly normalizing case")
text("Assume every legal ordinary expression in every valid context has a β-normal form. This includes subjects, assigned types and reduction in annotations. By Francisco R. Villatoro, Theorem 5.3 (2 December 2026), this implies strong normalization for binary marks. Hence EP holds.")
text("The step from weak normalization to marked strong normalization is external to our Lean build. Poll’s Corollary 13 states a result assuming only normalization of assigned types. We give another argument for the system-wide case. It avoids Poll’s substitution lemma and does not assume normalization of the diagonal closure of a specification. General EP remains open here.")
section("A change of codomain")
text("Use ★:★ and the rule (★,★,★). Put Y = (λz:★.z) ★. In context y:★ we may convert y’s type to Y since Y : ★ and Y ↠ ★. Thus λx:★.y has type Πx:★.Y. The corresponding marked term and its stored branch are")
eq("λx:★.keep(y,K)       with K = (λz:★.keep(z,★)) ★.<br/>K → keep(★,★) → ★.")
text("Without expansion the body can keep its declared type ★. The stored branch supplies precisely the new codomain ★. Form Πx:★.★ and make the final expansion to Πx:★.Y. Only this example’s marked term needs to normalize for this calculation.")
refs(proof("Lean theorem", "Intrinsic", 291), proof("Example", "MarkChecks", 86),
     link("Villatoro, Theorem 5.3", v1 + "#page=12"), link("Poll (1998)", poll),
     link("Prior results and scope", sources))
end()

page(2, "Rules and decoration")
title("Which type do we store?")
text("Take arbitrary sorts, axiom pairs and product triples. Use variables, sorts, products, annotated lambdas and applications up to bound names. Substitution avoids capture. Write ↠ for zero or more β steps anywhere and ≡ for β conversion. In the marked system include projection in both. A context is valid for a judgment if each declaration is sorted in its prefix using that judgment. For fresh x put Δ = Γ,x:A. Each rule uses one judgment throughout.")
eq("Axiom      ⊢ s : t in the empty context for an axiom (s,t).<br/>Start      Γ ⊢ A : s gives Δ ⊢ x : A.<br/>Weaken      Γ ⊢ m : T and Γ ⊢ A : s give Δ ⊢ m : T.<br/>Product      Γ ⊢ A : s and Δ ⊢ B : t give Γ ⊢ Πx:A.B : u for a rule (s,t,u).<br/>Abstract      Δ ⊢ b : B and Γ ⊢ Πx:A.B : s give Γ ⊢ λx:A.b : Πx:A.B.<br/>Apply      Γ ⊢ f : Πx:A.B and Γ ⊢ a : A give Γ ⊢ f a : B[a/x].")
text("Ordinary D can change T to U if T ≡ U and Γ ⊢D U : s. R can change T to U if T ↠ U, with no sort check. EP requires each Γ ⊢D m : T to have an R proof or to follow by one last expansion from")
eq("Γ ⊢R m : C      Γ ⊢R T : s      T ↠ C.")
text("This is Pollack and Poll’s reading. TLCA 23 prints a sort check on C and C ↠ T. That step is a reduction. It can be relabelled if already present, but cannot replace ordinary conversion. For example, at y:★ on page 1 the printed rules cannot assign y the redex Y.")
section("Decorations")
text("Write Γ ⊢ m : T [d] for an ordinary typing with decoration d. Variables and sorts keep their ordinary typings and syntax. Products and applications decorate the two premises. Conversion changes the assigned type by the D rule and leaves d alone. The lambda clause is")
eq("Γ ⊢ A : p [L]      Δ ⊢ b : B [c]      Δ ⊢ B : q [E]<br/>Γ ⊢ λx:A.b : Πx:A.B [λx:L.keep(c,E)] for (p,q,u).")
text("The recorded B is the actual introduction codomain, before later conversions. Erasing each keep by projection recovers the ordinary term. Every ordinary proof admits a decoration. Induct on the proof. At abstraction invert the decorated product premise, stripping final conversions. Use its components and rule in the displayed clause. At weakening rename the first decoration, using the transport proof on page 3.")
text("We use ordinary confluence, generation, substitution, subject reduction and type correctness. The latter says an assigned type is a sort or is sorted. Proofs for these rules appear in the earlier paper, pp. 5–7.")
refs(link("Printed sheet", sheet), proof("Decoration", "Decoration", 10), proof("Existence", "Decoration", 87),
     link("Earlier paper with appendices", repo + "output/pdf/passing-a-lambda.pdf"))
end()

page(3, "Two properties of decorations")
title("Typing and following a reduction")
section("1   /   The marked term has the plain type T")
text("Call an ordinary term plain when embedded without marks. Replace each declaration A in Γ by a marked X with X ↠ A. Require X and plain A to be sorted at a common sort in the preceding marked prefix. Plain valid contexts qualify, by induction on prefixes using the following embedding.")
text("Under these conditions ordinary proofs embed with plain subjects and types. Induct on the proof. At start convert the new variable from X to A using the given sorting. Weaken using the sorting of X. For products and abstractions extend by the plain domain. At abstraction read its sorting from the embedded product by stripping casts and tracing formation through weakening. Axioms, applications and conversions carry over directly.")
text("Now induct on the decoration. Projection gives d ↠ m. For a product extend by the decorated domain L. It has sort p by induction and reduces to A, sorted by embedding. At a lambda use the same extension. There c : B and E : q, so keep(c,E) : B. Plain B : q by embedding. Form Πx:L.B, abstract and convert to Πx:A.B, sorted by embedding.")
text("At application the assigned result substitutes the marked argument into the plain codomain. Reduce this argument to the plain one in each copy. The target is sorted by ordinary correctness for the function product, product inversion, substitution and embedding. Variables, sorts and converted targets use the plain embedding.")
section("2   /   Follow a path while keeping T")
eq("If Γ ⊢ m : T [d] and m ↠ n, some e has d ↠ e and Γ ⊢ n : T [e].")
text("First, rename into any valid context typing each image at its renamed declaration. Induct on decorations, extending the map under binders by the renamed domain. This permits changing x:A to x:X for A ↠ X. Ordinary subject reduction sorts X and conversion types x at A again.")
text("Likewise substitute decorated images at their exact substituted declarations, substituting their decorations in d. Extend by fixing the new variable and weakening older images. At a variable convert the image to the substituted assigned type. That type is sorted by tracing its proof to start, weakening or conversion. Generation gives convertibility to the declaration. All other cases act componentwise, using substitution composition at application.")
text("Now simulate one ordinary step. Rebuild around an inner step, using the declaration change in both the body and the stored branch if a domain changes. Convert a changed lambda type or application result back to the old sorted type. Outer conversions reuse their targets.")
text("For a head step let the lambda be used at Πx:X.Y. Strip conversions to find Πx:A.B. Confluence projects their equality to both components. Convert the argument to A, keeping its decoration. Contract the marked redex and project keep. Decorated substitution gives the body at B[a/x]. Convert to the sorted Y[a/x]. Compose for paths. Lean follows parallel steps by also stepping the body and argument first.")
refs(proof("Marked typing", "Binary", 167), proof("Renaming", "Decoration", 66),
     proof("Substitution", "Decoration", 141), proof("Head step", "Decoration", 188),
     proof("Path", "Decoration", 234))
end()

page(4, "The induction and the final step")
title("Recovering the product")
text("For a strongly normalizing d, assume the result at every reduct of every proper subterm. To justify this induction, add child edges to reduction. Prove accessibility for the combined relation by induction on reduction accessibility, then structurally on d. A step is covered by the outer induction. For a child, any step lifts to d. Its result in the child is a child of the resulting whole, hence accessible by the outer induction. This supplies the structural hypothesis for the child. Combined accessibility now allows the stated descent.")
section("Inference   /   Keep the context and subject fixed")
eq("If Γ is R-valid and Γ ⊢ m : T [d], find C with T ↠ C and Γ ⊢R m : C.")
text("Use that induction uniformly in Γ, m and T. An inner induction removes conversions. If we found an R type below the old target, it is convertible to the new target. Reduce to a common reduct. Variables and sorts start from the declaration or axiom in the valid context and use the same join.")
text("At a product, induction on the two components recovers their sorts exactly, since sorts cannot reduce. Extend by the first sorting before the second call. At application the returned function type reduces from Πx:A.B, so it is Πx:X.Y with A ↠ X and B ↠ Y. The argument type also reduces from A. Join it with X and reduce both assignments accordingly. Apply to the unchanged a. The result Y[a/x] reduces from B[a/x].")
text("At a lambda recover A : p, then b : C with B ↠ C under x:A. Follow this last path from the stored B : q [E]. Property 2 gives C : q [e] with E ↠ e. Since E is a proper subterm of the marked lambda, induction applies at e. Thus C : q in R. Use the original (p,q,u) to form Πx:A.C. Abstract to get exactly this reduct of Πx:A.B. This is the only descent requiring a reduction after taking a subterm.")
section("Conclusion   /   One last expansion if needed")
text("Property 1 and the theorem’s hypothesis supply a strongly normalizing decoration of every D judgment. Restore R validity by induction on context length. Trace the last declaration to start or weakening. Its ordinary sorting in the prefix gives the very same R sorting by inference in that now valid prefix. Thus inference applies to the full judgment.")
text("If T is a sort we are done. Otherwise ordinary correctness gives Γ ⊢D T : s. Apply inference again to get Γ ⊢R T : s. This is exactly the other R premise for expanding C to T.")
section("Lean boundary")
text("Lean implements keep(m,n) as (K m) n with fresh K. Expansion of binary syntax is injective and never gives bare K or K m. Thus a step at an expanded application is a component step or β. At a mark the left prefix can only step in m. The remaining cases are projection and a step in n. Induction reflects every step. Both paths of a common-reduct cast then reflect to binary conversion. Typing translates by induction, and accessibility transfers back.")
refs(proof("Descent", "Marks", 103), proof("Inference", "MarkedEP", 22), proof("Conclusion", "MarkedEP", 75),
     proof("Reflection", "Intrinsic", 153), proof("Translation", "Intrinsic", 240))
end()
c.save()
