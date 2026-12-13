"""Build the parallel-development note with ReportLab 4.4.9."""
from layout import end, eq, gray, link, page, proof, section, setup, text, title

c, repo, sources = setup("parallel-development.pdf", "One test for expansion postponement",
                         "609de5b1a021f16b29f738af4eab26e1c1100c7b")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"


def refs(*items):
    text("   /   ".join(items), "UI", 10, 14, gray)


page(1, "The criterion")
title("One test for expansion postponement")
text("Can every expansion in a typing proof wait until the last step? It suffices to test one particular reduction of a lambda. We choose the binder’s type after repairing the argument. We prove the equivalence and show why a fixed number of rounds on the type cannot work. The universal test remains open.")
section("Theorem 1   /   A single complete development")
text("Fix any pure type specification. Write R for typing by reduction alone, ↠ for zero or more β contractions, and m⁺ for contracting all redexes already present in m, in parallel. Write Γ ⇝ Δ when a suffix of Γ is reduced declaration by declaration, each new type checked in R at some sort in its new prefix. The suffix may be empty.")
text("Historical expansion postponement (EP) holds exactly when the following test always succeeds. Start with the two R premises of an abstraction, and allow Γ ⇝ Δ.")
eq("Γ, x:A ⊢R b : B           Γ ⊢R Πx:A.B : s")
text("Find v and W satisfying all three conditions.")
eq("λx:A⁺.b⁺ ↠ v               Πx:A.B ↠ W                   Δ ⊢R v : W")
text("The test may reduce the subject further. EP itself must keep the original subject, context and type. Page 3 proves why the weaker output of the test suffices.")
section("The exact rules")
text("Take any set of sorts, any relation of axiom pairs and any relation of product triples. Use variables, sorts, application, annotated λ and dependent Π up to bound names. Reduction includes annotations. Substitution avoids capture. In each rule J is either R throughout or ordinary typing D throughout. Write Ξ = Γ,x:A with x fresh.")
eq("Axiom      ⊢J s : t for any axiom (s,t).<br/>Start      Γ ⊢J A : s gives Ξ ⊢J x : A.<br/>Weaken      Γ ⊢J m : T and Γ ⊢J A : s give Ξ ⊢J m : T.<br/>Product      Γ ⊢J A : s and Ξ ⊢J B : t give Γ ⊢J Πx:A.B : u for a triple (s,t,u).<br/>Abstract      Ξ ⊢J b : B and Γ ⊢J Πx:A.B : s give Γ ⊢J λx:A.b : Πx:A.B.<br/>Apply      Γ ⊢J f : Πx:A.B and Γ ⊢J a : A give Γ ⊢J f a : B[a/x].")
text("R can change a type B to A when B ↠ A. D can change B to A when B and A are β-convertible and Γ ⊢D A : s. EP asks that Γ ⊢D m : A imply either Γ ⊢R m : A or one final expansion from Γ ⊢R m : B and Γ ⊢R A : s with A ↠ B. Both premises must use R alone.")
refs(proof("Rules", "Rules", 69), proof("Test", "Parallel", 76),
     proof("Lean equivalence", "Parallel", 184), link("Printed question", sheet))
end()

page(2, "Why one round suffices")
title("How to keep the remaining rounds")
section("Parallel reduction")
text("A round m ⇒ u fixes variables and sorts and may step in both components of an application, product or lambda. At (λx:A.b) a it may instead take b ⇒ y and a ⇒ c and return y[c/x]. Identity is allowed. The complete development m⁺ uses this last option at every existing redex. It leaves newly created redexes for later. Any finite reduction is a sequence of rounds and conversely.")
text("If m ⇒ u then u ⇒ m⁺. Induct on the step. A contracted redex uses parallel substitution, proved by induction under binders with lifted substitutions. If a redex was left intact, contract it now using the two induction steps. At an application whose function was not a lambda, take congruence, even if a lambda has just appeared. The other constructors preserve the two component steps.")
section("Projection")
text("Two steps from m therefore meet in one step each. Slide a single step along a finite reduction by drawing one such diamond at a time. Repeat for each round. If m ↠ v and m reaches u in k rounds, there is a z with")
eq("v ⇒ ··· ⇒ z (k rounds)                 u ↠ z .")
text("Say that a request u at type T can be met in Δ if there are v,W with u ↠ v, T ↠ W and Δ ⊢R v : W. Suppose every one-round request from an R judgment can be met in its own context. Then every finite request can. Meet the first round and project the remaining rounds onto the new typed term. Induct on that smaller count. Zero rounds need no change. The size of the new typing proof does not matter.")
section("First use this argument only for lambdas")
text("Assume the test. From Γ ⊢R λx:A.b : T, inversion recovers the introduction premises at some Πx:A.B with Πx:A.B ↠ T. Peel trailing reductions. Weakening shifts the two premises, inserting the declaration before x in the body. No other rule can introduce a lambda.")
text("For a single round its endpoint reduces to λx:A⁺.b⁺ by the triangle above. Apply the test. Join the returned type with T by β confluence, which follows from the same diamonds. Reduce the returned type to that join. This meets the request in Δ.")
text("Every further reduct is still a lambda. Projection thus iterates this restricted argument, with Δ fixed after the first round. Even an empty path can start with an identity step if the context changes. We can now request any reduction of an R-typed lambda.")
refs(proof("Triangle", "Beta", 166), proof("Projection", "Parallel", 35),
     proof("Iteration", "Parallel", 49), proof("Lambda paths", "Parallel", 101))
end()

page(3, "Proof of Theorem 1")
title("Choose the binder before substituting")
section("From lambdas to arbitrary terms")
text("Assume the test. Given Γ ⊢R m : T, Γ ⇝ Δ and m ⇒ u, we meet u at T in Δ by induction on the typing. Axioms weaken into Δ. Variables use the reduced declaration types. Weakening pulls the step back along the shift and weakens the repaired typing in the target. Join any trailing type reduction with the returned type. For a product first repair the domain, then extend the context change with that domain and repair the codomain. Both sorts are unchanged. Lambda requests were proved on page 2.")
text("Suppose f : Πx:A.B and a : A. For a componentwise step on f a, repair f and a separately. The new product domain and the new argument type both come from A. Join them, reduce both types to use that domain and apply. The new codomain Y comes from B. For repaired argument d, substitution gives B[a/x] ↠ Y[d/x].")
text("For an outer contraction write f = λx:L.b, b ⇒ y and a ⇒ c. Repair the argument, giving c ↠ d and Δ ⊢R d : W with A ↠ W. Inverting f gives L ↠ A. Apply the lambda result of page 2 to this path.")
eq("λx:L.b ↠ λx:W.y")
text("We obtain λx:K.z at Πx:X.Y in Δ with W ↠ K, y ↠ z and B ↠ Y, by componentwise inversion. We need no sorting proof for W. Invert the new lambda. Its body has type F under x:K with F ↠ Y. Since d has type K by reduction, exact substitution gives z[d/x] at F[d/x]. Reduce this type to Y[d/x]. We have")
eq("y[c/x] ↠ z[d/x]             B[a/x] ↠ Y[d/x]")
section("From arbitrary requests to EP")
text("In a fixed context projection now meets any finite request. Induct on D to infer an R type below the requested type, keeping the subject unchanged. Sorts cannot reduce, so axiom, start, weakening and product follow directly. Conversion joins the inferred and requested types. Application joins the two domain reducts as above, keeping a unchanged.")
text("At abstraction we have the body at C with B ↠ C and the original sorted product Πx:A.B in R. Inversion gives a rule (s,t,u), A : s in Γ and B : t under x:A. Meet the request C from B at sort t under x:A. This yields F : t with C ↠ F. Reduce the body type to F, form Πx:A.F and abstract. Finally an ordinary target is either a sort or itself sorted. In the second case apply the finished inference theorem to its sorting proof, supplying the R premise for the one final expansion.")
refs(proof("Contraction", "Parallel", 118), proof("One round", "Parallel", 151),
     proof("Inference", "Repair", 37), proof("Final step", "Repair", 30))
end()

page(4, "Converse and limits")
title("Why the type may take longer")
section("The converse and the rule orientation")
text("Every R proof is sound in D. For a type reduction, ordinary correctness of types gives a sort, which cannot change, or a sorting proof. Ordinary subject reduction supplies the new sorting proof. Also Γ ⇝ Δ preserves D typing by ordinary conversion on variable images. Thus EP applied after this context change and the complete development gives the test with v equal to the developed lambda. Drop the possible last expansion.")
text("These standard PTS facts use no normalization (Poll, Theorem 2). Exact substitution in R follows by induction on typing, lifting under both binders. See the linked proofs below. The historical rule on page 1 follows Pollack’s Table 6 and Poll’s opening display. The printed TLCA rule instead checks B and requires B ↠ A. This makes its expansion redundant. The first note gives a counterexample to the literal replacement.")
section("Theorem 2   /   There is no constant bound on the type")
text("Use one sort ★, the axiom ★ : ★ and the sole triple (★,★,★). Let A(n) be the function ignoring n arguments of type ★ and returning ★, applied left to right to n copies of ★. Put A(0) = ★. For example, two rounds are necessary at n = 2.")
eq("((λx:★.λy:★.★) ★) ★ ⇒ (λy:★.★) ★ ⇒ ★")
text("The function has n nested product binders ending in ★. Each application removes one binder, so A(n) : ★ in R. For n positive only the first application is a redex. A round either leaves A(n) unchanged or takes it to A(n - 1). Consider the closed judgment")
eq("⊢R λw:★.(λx:A(n).x) ★ : Πw:★.A(n) .")
text("Give the identity type Πx:A(n).A(n). Reduce just the domain to ★ and apply to ★. The result still has type A(n), so abstraction gives the displayed R judgment. One development yields λw:★.★. This term has no proper reduct and its only R type is Πw:★.★ by lambda inversion and irreducibility of the sole sort. Thus even allowing arbitrary further subject reduction, exactly n rounds on the type are necessary and sufficient.")
section("The open step")
text("Each example succeeds. What is missing is a proof that every individual input to Theorem 1 succeeds, or one input excluding every pair v,W. The body’s inferred type and a sortable codomain may have a common reduct without any supplied proof that this reduct is sortable in R.")
refs(proof("Subject reduction", "Subject", 98), proof("Soundness", "Subject", 130), proof("Context", "Subject", 144),
     proof("Substitution", "Regular", 91), proof("Sharp bound", "Delay", 163),
     link("Sources", sources), link("First note", repo+"output/pdf/one-codomain.pdf"))
end()
c.save()
