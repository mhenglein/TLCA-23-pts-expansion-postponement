"""Build the parallel-development note with ReportLab 4.4.9."""
from layout import end, eq, gray, link, page, proof, section, setup, text as paragraph, title

c, repo, sources = setup("parallel-development.pdf", "One test for expansion postponement",
                         "609de5b1a021f16b29f738af4eab26e1c1100c7b")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"


def text(s):
    paragraph(s, size=12, leading=15.5, gap=8)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray)


page(1, "The criterion")
title("One test for expansion postponement")
text("Can every expansion in a typing proof wait until the last step? For Pollack’s historical rule, one test on lambdas suffices. We choose the binder’s type after repairing the argument. The universal test remains open. The printed TLCA rule differs in two places and fails as a replacement for ordinary conversion (page 4).")
section("Theorem 1   /   A single complete development")
text("Fix any pure type specification. Write R for typing by reduction alone, ↠ for zero or more β contractions, and m⁺ for contracting all redexes already present in m, in parallel. Write Γ ⇝ Δ when a suffix of Γ is reduced declaration by declaration, each new type checked in R at some sort in its new prefix. The suffix may be empty.")
text("Historical expansion postponement (EP) holds exactly when the following test always succeeds. Take any Γ ⇝ Δ and any two R premises of an abstraction as follows.")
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
text("If m ⇒ u then u ⇒ m⁺. Induct on the step. A contraction uses parallel substitution, proved by induction with lifted substitutions. If a redex was left intact, contract it now using both induction steps. Otherwise use congruence, even for a newly exposed lambda.")
section("Projection")
text("Two steps from m thus meet in one step each. Slide a step along a path, one diamond at a time. Repeat for k steps. If m ↠ v and m reaches u in k rounds, some z satisfies")
eq("v ⇒ ··· ⇒ z (k rounds)                 u ↠ z .")
text("Meet u at T in Δ by finding v,W with u ↠ v, T ↠ W and Δ ⊢R v : W. If every R judgment can meet a one-round request in its own context, it can meet any finite request. Repair the first round. Project the rest onto the typed output and induct on the smaller count. Zero rounds are immediate.")
section("Substitution and inversion")
text("For J = D or R, Γ,x:A ⊢J b : B and Γ ⊢J a : A give Γ ⊢J b[a/x] : B[a/x]. In general, substitute into a valid context by typing each image at its substituted declaration. Induct on typing, lifting under binders. At abstraction the product supplies the domain. Paths respect substitution. Variable images give insertion under binders.")
section("Iterate first on lambdas alone")
text("From Γ ⊢R λx:A.b : T recover Γ,x:A ⊢R b : B and Γ ⊢R Πx:A.B : s with Πx:A.B ↠ T. Peel reductions and insert weakenings before x. Likewise a product at sort u gives the formation premises and a triple ending in u, since sorts cannot reduce.")
text("By the triangle, the endpoint of any single round reduces to λx:A⁺.b⁺. Apply the test with the recovered premises and Γ ⇝ Δ. Join the returned type with T by confluence, which follows from the same diamonds. Reduce to that join.")
text("Reducts are still lambdas. Iterate by projection with Δ fixed after the first step. For an empty path use identity. Thus if Γ ⇝ Δ every request from an R-typed lambda in Γ can be met in Δ.")
refs(proof("Triangle", "Beta", 166), proof("Projection", "Parallel", 35),
     proof("Iteration", "Parallel", 49), proof("Lambda paths", "Parallel", 101))
end()

page(3, "Proof of Theorem 1")
title("Choose the binder before substituting")
section("From lambdas to arbitrary terms")
text("Assume the test. For Γ ⊢R m : T, Γ ⇝ Δ and m ⇒ u, meet u at T in Δ by induction on typing. Axioms weaken. Variables use reduced declarations. Weakening pulls the step back along the shift, then weakens the result. Join a trailing type reduction with the returned type. In a product repair the domain, extend the context change and repair the codomain. Both sorts stay fixed. Page 2 covers lambdas.")
text("Suppose f : Πx:A.B and a : A. For a componentwise step on f a, repair f and a. Join their two domain reducts of A. Reduce both types to use that domain and apply. For new codomain Y and repaired argument d, substitution gives B[a/x] ↠ Y[d/x].")
text("For a root step f = λx:L.b, b ⇒ y and a ⇒ c. Repair c to d with Δ ⊢R d : W and A ↠ W. Inversion gives b : C under x:L, a sorted Πx:L.C and Πx:L.C ↠ Πx:A.B. Thus L ↠ A. Use the lambda result on this path.")
eq("λx:L.b ↠ λx:W.y")
text("We obtain λx:K.z at Πx:X.Y in Δ with W ↠ K, y ↠ z and B ↠ Y, by componentwise inversion. We need no sorting proof for W. Invert the new lambda. Its body has type F under x:K with F ↠ Y. Since d has type K by reduction, exact substitution gives z[d/x] at F[d/x]. Reduce this type to Y[d/x]. We have")
eq("y[c/x] ↠ z[d/x]             B[a/x] ↠ Y[d/x]")
section("Lemma   /   Recover the original subject and context")
text("Take Δ = Γ. Projection now meets every finite request. In particular if Γ ⊢R B : t and B ↠ C, some F with C ↠ F has Γ ⊢R F : t. Here t is a sort and cannot change.")
text("We claim that Γ ⊢D m : A gives some E with A ↠ E and Γ ⊢R m : E. We rebuild this judgment by induction on D. We never reverse a subject or context reduction.")
text("Axiom, start, weakening and product follow because the sort premises stay exact. In conversion join the inferred and requested types. In application join the two domain reducts as above, keeping f and a unchanged.")
text("At abstraction we have b : C under x:A with B ↠ C and the original sorted Πx:A.B in R. Invert it. For some triple (s,t,u) we have A : s in Γ and B : t under x:A. Use the fixed-context fact on B ↠ C there. Reduce the type of b to F, form Πx:A.F by the same triple and abstract the original b.")
text("For Γ ⊢D m : A, either A is a sort and E = A, or Γ ⊢D A : s by correctness of types. Apply the proved claim also to this last proof. Then Γ ⊢R A : s, so the single final expansion is legal.")
refs(proof("Contraction", "Parallel", 118), proof("One round", "Parallel", 151),
     proof("Inference", "Repair", 37), proof("Final step", "Repair", 30))
end()

page(4, "Converse and limits")
title("Why the type may take longer")
section("The converse and the rule orientation")
text("Assume EP. Poll’s Theorem 2 gives ordinary subject reduction and correctness of types. Hence R is sound in D. For a type reduction the old type is a sort and cannot change, or has a sorting proof that transports to the new type. For Γ ⇝ Δ, D typing transfers by identity substitution. At each declaration the old type is sorted by induction, and conversion types the new variable at that old type. Thus in Δ the developed lambda has the original product type in D. Apply EP and discard its possible final expansion. This gives the test with v equal to the developed lambda.")
text("Page 1 follows Pollack’s Table 6 and Poll’s opening display. The literal TLCA rule checks B and requires B ↠ A. It duplicates reduction. Take the sole sort ★ with ★ : ★ and the triple (★,★,★). In x:★ the type Q = (λz:★.z) ★ has sort ★ in R and reduces to ★. Conversion gives x : Q. The printed rules can only give x : ★, since its declaration type cannot reduce. Thus the literal replacement fails.")
section("Theorem 2   /   No uniform bound on parallel rounds")
text("In this same system let A(n) be the function ignoring n arguments of type ★ and returning ★, applied left to right to n copies of ★. Put A(0) = ★. For n = 2 we get")
eq("((λx:★.λy:★.★) ★) ★ ⇒ (λy:★.★) ★ ⇒ ★")
text("The function has n nested product binders ending in ★. Each application removes one binder, so A(n) : ★ in R. For n positive there are n application nodes and exactly one visible redex. A round leaves A(n) unchanged or contracts that first application, exposing A(n - 1). Consider the closed judgment")
eq("⊢R λw:★.(λx:A(n).x) ★ : Πw:★.A(n) .")
text("Give the identity type Πx:A(n).A(n). Reduce just its domain to ★ and apply to ★. The result has type A(n), so abstraction gives the displayed judgment. One development yields λw:★.★, already normal. Its only R type is Πw:★.★ by lambda inversion and the sole axiom. Thus exactly n rounds on the type are necessary and sufficient. One typing rule can use a path of any finite length.")
section("The open step")
text("Every example succeeds. Does each input to Theorem 1 admit v,W? Confluence joins an inferred body type with a sortable codomain, but supplies no R sorting proof for the join. A counterexample must exclude every such pair.")
refs(proof("Subject reduction", "Subject", 98), proof("Soundness", "Subject", 130), proof("Context", "Subject", 144),
     proof("Substitution", "Regular", 91), proof("Sharp bound", "Delay", 163),
     link("Sources", sources), link("First note", repo+"output/pdf/one-codomain.pdf"))
end()
c.save()
