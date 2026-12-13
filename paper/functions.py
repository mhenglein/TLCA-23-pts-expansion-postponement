"""Build the four-page note and four appendices at the revision containing the checked theorem."""
from functools import partial
from layout import end, eq, gray, link, page as layout_page, proof, section, setup, text as paragraph, title

page = partial(layout_page, total=8)
c, repo, sources = setup("passing-a-lambda.pdf", "Passing one lambda to another",
                         "ce97d0fcf423bf45f247dcfc8b9449eb9b4fdecd")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://doi.org/10.1017/S095679689700292X"


def text(s):
    paragraph(s, size=12, leading=15.3, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "Two results")
title("Passing one lambda to another")
text("The replacement of conversion as printed in TLCA 23 is false. For the historical rule of Pollack and Poll we prove a criterion and a positive case. Its full generality remains open.")
text("Fix any pure type specification, given by sorts, axiom pairs and product triples. Write m ↠ n for zero or more β contractions anywhere, including in annotations and under binders. Say n is below m. Ordinary typing D permits conversion. R permits only reductions of the assigned type. The rules are on page 2.")
section("Theorem 1   /   The printed replacement fails")
text("For Γ ⊢D m : A we want Γ ⊢R m : A or one last expansion. Here are the two proposed sets of premises for that last step. Both use R throughout.")
eq("Printed      Γ ⊢R m : B and Γ ⊢R B : s with B ↠ A.<br/>Historical      Γ ⊢R m : B and Γ ⊢R A : s with A ↠ B.")
text("If the input already uses only the printed rules, relabel each printed expansion as a reduction. The request to replace ordinary conversion is stronger. Take distinct sorts o and i with only o:o and (o,o,i). In context x:o put A = (λy:o.y) o. The product Πy:o.o has sort i. Thus A has sort o in R and A ↠ o. Both conversion and a historical expansion give x:A. In R strip final reductions on x. Its declaration gives o and that sort cannot reduce. Thus the printed replacement loses this judgment.")
section("Theorem 2   /   A test for historical postponement")
text("Write EP for the historical requirement above, for every D judgment. It holds exactly when the following test succeeds for all contexts, terms and sorts. Take d = λy:X.c and assume")
eq("Γ,x:L ⊢R b : B      Γ ⊢R Πx:L.B : s      Γ ⊢R d : L.")
text("For every b[d/x] ↠ U there must be V and T such that")
eq("U ↠ V      B[d/x] ↠ T      Γ ⊢R V : T.")
text("Here the argument already has the exact type L, so substitution itself works. Later reductions can expose new calls. It suffices to study them when one lambda is passed to another.")
text("In particular EP holds if no result sort of a product rule is a domain sort of any product rule. This includes the example above. No normalization or uniqueness hypothesis is needed.")
refs(proof("The test", "Functions", 93), proof("Equivalence", "Functions", 155),
     proof("Example", "Functions", 209), link("TLCA 23", sheet), link("Poll (1998)", poll),
     link("Source notes", sources))
end()

page(2, "Typing and the proof strategy")
title("How to keep the subject unchanged")
text("Terms are variables, sorts, applications, lambdas and products. Use the same judgment throughout each rule. Contexts grow by fresh declarations. We work up to renaming of binders and avoid capture. Put Δ = Γ,x:A.")
eq("Axiom      ⊢ s : t in the empty context for an axiom (s,t).<br/>Start      Γ ⊢ A : s gives Δ ⊢ x : A.<br/>Weaken      Γ ⊢ m : T and Γ ⊢ A : s give Δ ⊢ m : T.<br/>Product      Γ ⊢ A : s and Δ ⊢ B : t give Γ ⊢ Πx:A.B : u for a rule (s,t,u).<br/>Abstract      Δ ⊢ b : B and Γ ⊢ Πx:A.B : s give Γ ⊢ λx:A.b : Πx:A.B.<br/>Apply      Γ ⊢ f : Πx:A.B and Γ ⊢ a : A give Γ ⊢ f a : B[a/x].")
text("D can change B to a β-convertible A if Γ ⊢D A : s. R can change B to A when B ↠ A with no sorting premise. The appendices prove the facts we use about reduction, substitution, generation, ordinary type correctness and subject reduction. In particular R implies D.")
section("Necessity")
text("Substitution gives Γ ⊢R b[d/x] : B[d/x]. Pass to D, reduce the subject to U, apply EP, and omit any last expansion. This gives the test with V = U.")
section("Sufficiency   /   The bridge back to EP")
text("Say m at T handles requests in Γ if every m ↠ u admits u ↠ v and T ↠ w with Γ ⊢R v : w. Assume the test. Pages 3 and 4 prove that every R judgment handles requests. We explain first why that suffices.")
text("First prove by structural induction on D that Γ ⊢D m : A gives Γ ⊢R m : B for some A ↠ B. Axiom, start, weakening and product follow directly since sorts cannot reduce. At conversion join the returned and requested types by Church–Rosser. At application the returned product has both components reduced. Join its domain with the returned argument type, reduce the assigned types accordingly and apply. Substitution preserves the codomain reduction.")
text("At abstraction the induction gives Πx:A.B at its original sort, and b at some E below B. Product inversion gives B at a sort under x:A. Ask that judgment to follow B ↠ E. Its answer F below E has the same sort. Reduce the body type to F, form Πx:A.F and abstract. This ends the induction.")
text("Now use that theorem twice. Apply it to the input. If A is a sort then B = A. Otherwise ordinary type correctness gives Γ ⊢D A : s. Apply the theorem to this separate derivation, of any size. The sort cannot reduce, so Γ ⊢R A : s. The historical expansion now restores A. No induction on the size of the type derivation is required.")
refs(proof("Rules", "Rules", 69), proof("Substitution", "Regular", 91),
     proof("Subject reduction", "Subject", 127), proof("Soundness", "Subject", 130),
     proof("Induction", "Repair", 37), proof("Last step", "Repair", 30))
end()

page(3, "The two inductions")
title("Where can a new call appear?")
section("1   /   Following reductions in R")
text("We need just one implication in a fixed context. If f at Πx:A.B and a at A handle requests, then so does f a at B[a/x]. Page 4 proves this. Appendix D gives the precise induction below.")
text("Induct on an R proof. Allow a renaming into any valid R context in which each renamed variable has an R type below its renamed declaration. Include the shifts from all later declarations. A valid target provides its variables at their declared types and all axiom judgments. Prove that the renamed subject at the renamed type handles requests. Also, for a product subject retain a formation triple and the two separate conclusions for its components in their original contexts. These record how to use the domain and codomain inductions separately.")
text("Axioms persist. Variables use their given types. Weakening restricts the renaming to the old variables, fixing the bound variable for a product component. A final type reduction joins the renamed endpoint with the returned type and retains the product information. At application use the fixed-context implication. Renaming commutes with instantiation.")
text("For a product, any requested reduct reduces the two components. Follow the domain request, getting a further domain D at the same sort. Extend the renaming with the variable of type D. The old domain reduces to D, so the codomain induction applies. Its returned sort is unchanged. Form the product. The two premise inductions give the retained information.")
text("At a lambda use the two inductions retained for its product premise. First follow the domain request as above. In that extension follow the body request. The body now has a type below the old codomain. Ask the codomain induction to follow this very reduction. Reduce the body type to the answer and form the new product at the original sort. Abstract. This handles arbitrary requests by induction on the original proof. The identity renaming gives the claim since each R proof supplies a valid context.")
section("2   /   Splitting a request after substitution")
text("For any y[v/x] ↠ U either v reaches a lambda or there are y′ and v′ with")
eq("y ↠ y′      v ↠ v′      U ↠ y′[v′/x].")
text("Write m⁺ for one complete development. It contracts all redexes already present. At a redex it develops the body and argument recursively and substitutes. If v is not a lambda, (y[v/x])⁺ = y⁺[v⁺/x]. Prove this for simultaneous substitutions with no lambda images. Lifting preserves the condition. A visible redex uses substitution composition. A new redex at an application would need a variable in function position replaced by a lambda. This condition concerns just the start of a round. An image may become a lambda in that very round.")
refs(proof("Renaming induction", "Root", 188), proof("Application implication", "Root", 233),
     proof("One development", "Functions", 51), proof("Split", "Functions", 81), proof("Triangle", "Beta", 166))
end()

page(4, "Application and consequence")
title("Ask for the function twice")
text("To finish the split, write the path in k parallel rounds (Appendix A). A round may contract any subset of current redexes, recursively reducing both body and argument before a chosen contraction. For a round m ⇒ n the triangle lemma gives n ⇒ m⁺. Applied twice it gives m⁺ ⇒ n⁺. Thus development preserves reduction. Induction on k shows that U reduces to the k-fold development of y[v/x]. If one of the first k terms v, v⁺, … is a lambda, use the first case. Otherwise page 3 gives the equation at every round, proving the second case.")
text("For example with ★:★ and (★,★,★), take y = x ★ and v = λw:★.w. Both terms are normal. Their instance reduces to ★, which separate developments cannot produce.")
section("The application implication")
text("Suppose f at Πx:A.B and a at A handle requests. Take f a ↠ U. Until the first outer contraction the two components reduce separately. If there is none, follow each component request, join the two returned domains as on page 2 and apply. Otherwise")
eq("f ↠ λx:L.y      a ↠ v      y[v/x] ↠ U.")
text("We will request some λx:L.b from f and some reduct of v from a. Let the argument answer be d at W below A. The first function answer is a lambda at a product whose domain A′ is below A. By lambda generation its annotation reduces to A′, so L ↠ A′. Join A′ and W at Z. Now ask the original function hypothesis for λx:Z.b. This request needs no typing at Z. Its answer is a lambda λx:K.z with b ↠ z and W ↠ Z ↠ K. Thus d has type K in R.")
text("Generation gives z:E under x:K and a sorted Πx:K.E in R. Indeed, strip final reductions and transport weakening below the binder. The assigned codomain C satisfies E ↠ C by generation and B ↠ C by the function hypothesis. Here K can be a proper reduct of the earlier domain.")
text("If the split gives y′ and v′, request b = y′ and the argument v′. Then U ↠ z[d/x]. Exact substitution types this term at E[d/x]. Reduce to C[d/x], below B[a/x].")
text("Otherwise request b = y and a lambda below v. Its answer d is still a lambda. Join U and z[d/x] at J, both being below y[v/x]. Apply the test on page 1 to z, K, E, d and the path to J. The returned subject is below U. Join its type, below E[d/x], with C[d/x]. The join is below B[a/x]. This proves the implication.")
section("Why the rule condition works")
text("In the test d is a lambda, so its R type L is a product. Formation of Πx:L.B gives a triple (u,t,s) with L of sort u. Inverting this typing of L gives a triple (p,q,u). If no such pair exists the test holds vacuously. With such pairs the test remains to be proved or refuted in general.")
refs(proof("Parallel bound", "Delay", 11), proof("Matching", "Functions", 106),
     proof("Application", "Functions", 131), proof("Rule condition", "Functions", 194),
     proof("Example", "Functions", 236))
end()
page(5, "Appendix A   /   Raw reduction")
title("Parallel rounds and substitution")
section("Definition")
text("Variables and sorts step to themselves. A round ⇒ may act in both children of any constructor, keeping that constructor. This includes both components of each binder. A second option for an application is")
eq("b ⇒ c and a ⇒ d imply (λx:A.b) a ⇒ c[d/x].")
text("Identity follows by induction. Each round gives a β path by induction, contracting the root last above. Finite rounds include every β path by using identity on unchanged children.")
section("Substitution in a round")
text("Renaming preserves rounds by induction, fixing each binder. For contraction use (b[a/x])ρ = (bρ)[aρ/x] by structural induction with x fresh.")
text("If b ⇒ c and σ(i) ⇒ τ(i) for each variable i, then b[σ] ⇒ c[τ]. Induct on the round. Variables use their image steps. A binder fixes its variable and weakens all old images by the renaming property. For a contraction use the two inductions and contract. For x fresh use (c[d/x])[τ] = c[τ][d[τ]/x] by induction on c, fixing x in c[τ]. Iterating gives compatibility of ↠ with substitution.")
section("The triangle and its consequences")
text("Development fixes variables and sorts. It recurses through each constructor, except that at a visible redex it returns b⁺[a⁺/x]. If m ⇒ n then n ⇒ m⁺. Induct on the round. A root contraction uses the substitution property on the two induction results. If a visible redex was kept, its head remains a lambda. Contract now using the body and argument inductions. At any other constructor use congruence, even if a new redex has just appeared.")
text("Two rounds from the same term therefore meet in one round each. A rectangular grid of these diamonds joins two finite paths. A zigzag is joined by induction, joining the two paths out of each intermediate point. This gives Church–Rosser.")
text("For k rounds from m to U, induct on k. Zero rounds give identity. If m ⇒ n comes first, U reduces to the (k−1)-fold development of n. Now n ⇒ m⁺. The triangle applied twice preserves rounds under development, so U reduces to the k-fold development of m.")
text("For the split, let D(k,v) be k developments of v. By induction either v reaches a lambda or D(k,y[v/x]) = D(k,y)[D(k,v)/x]. At zero use equality. At k+1 a lambda v suffices. Otherwise use the equation on page 3 once. Apply induction at k to y⁺ and v⁺. Prefix v ↠ v⁺ in the lambda case. In the other case the equality is exactly the one needed. The bound above gives the path out of U.")
refs(proof("Finite split", "Functions", 64), proof("Parallel substitution", "Beta", 136), proof("Confluence", "Beta", 231),
     proof("Monotonicity", "Development", 8), proof("Counting", "Parallel", 24))
end()

page(6, "Appendix B   /   Structural facts")
title("Exact substitution and generation")
section("Lemma B1   /   Exact transport")
text("Use J for either D or R. A valid context provides each variable at its declared type and all axiom judgments in J. Every J derivation gives validity by induction. Start and weakening extend the available variables and axioms. At abstraction use the product premise for the outer context. From Γ ⊢J Πx:A.B : T we have Γ ⊢J A : s for some s. Induct on the proof. Formation supplies this, weakening weakens it, and a type change keeps it.")
text("Suppose Γ ⊢J m : T and Δ is valid. For each x:A in Γ assume Δ ⊢J σ(x) : A[σ]. Then")
eq("Δ ⊢J m[σ] : T[σ].")
text("Induct on typing. Axioms use validity. Start uses the image. Weakening restricts σ. At a product use the domain induction to sort A[σ]. Under x:A[σ] fix x by start and weaken the old images. Apply the codomain induction in that extension and form the product. At a lambda first transport the product premise. Its domain is sorted by the fact above. Use the same extension for the body induction. Application uses substitution composition. Type changes use Appendix A on the type paths and, in D, induction on the sorting premise.")
text("Taking all images except the last to be themselves gives instantiation. Also a proof under Γ,x:A can be used under Γ,y:X,x:A when Γ ⊢J X : s and y is fresh. The domain A is sorted in Γ by induction on a judgment in Γ,x:A, going back to start or weakening. Weaken that sorting by X and use all variables as images in the new valid context.")
section("Lemma B2   /   The actual binder")
text("Write F ~ T for F ↠ T in R and F ≡ T in D. For a product Γ ⊢J Πx:A.B : T, some (s,t,u) is a rule with Γ ⊢J A : s, Γ,x:A ⊢J B : t and u ~ T. For Γ ⊢J λx:A.b : T, some E and s satisfy")
eq("Γ,x:A ⊢J b : E      Γ ⊢J Πx:A.E : s      Πx:A.E ~ T.")
text("Induct on each typing. Formation or abstraction supplies the witnesses by reflexivity. A type change composes the last path. For weakening use B1 to insert the fresh declaration before x in the inner proof and weaken the outer proof directly. No other rule concludes either shape. A reduction of a product or a lambda keeps the constructor and reduces its components, by induction on the path. Thus in R with T = Πx:D.C the last display forces A ↠ D and E ↠ C. In D join the two products first and project to get convertibility of the components.")
refs(proof("Transport", "Regular", 77), proof("Insertion", "Regular", 99),
     proof("Products", "Functions", 160), proof("R lambdas", "Repair", 64),
     proof("D lambdas", "Subject", 59))
end()

page(7, "Appendix C   /   Ordinary typing")
title("Why reduction of the subject works in D")
section("Lemma C1   /   Type correctness")
text("If Γ ⊢D m : T then T is a sort or Γ ⊢D T : s for some s. Induct on typing. Axiom and product end at sorts. Start weakens its premise by its own declaration. Weakening keeps a bare sort or weakens the proof for T. Abstraction and conversion supply a sorting premise. For application the function type Πx:A.B is a product, so induction gives its sort. Lemma B2 supplies Γ,x:A ⊢D B : t. Lemma B1 with Γ ⊢D a : A gives Γ ⊢D B[a/x] : t.")
section("Lemma C2   /   A changed declaration")
text("Suppose Γ,x:A ⊢D m : T, Γ ⊢D A : s, Γ ⊢D X : u and A ↠ X. Then Γ,x:X ⊢D m : T. In the new context x has type X. Weaken the proof of A : s by X, then convert x back to A. All older variables keep their declarations by weakening. Use B1 with the identity images. This use of conversion is confined to D.")
section("Lemma C3   /   Parallel preservation")
text("If Γ ⊢D m : T and m ⇒ n, then Γ ⊢D n : T. Induct on typing. Axioms and variables stay fixed. For weakening a step on a term omitting the fresh variable still omits it, since substitution in a contraction creates no fresh free name. Use induction before weakening. A last conversion can be repeated unchanged.")
text("At a product apply both inductions. If A ⇒ X, the domain induction sorts X. Use C2 on the reduced codomain, then form the product. At a lambda use the product induction on Πx:A.B ⇒ Πx:X.B, so B2 gives a sorted X. Use the body induction and C2, abstract at Πx:X.B, then convert back using the original sorted product.")
text("At application use f : Πx:A.B and a : A. For a retained application the two inductions give g : Πx:A.B and d : A with a ⇒ d. Apply and convert B[d/x] to B[a/x], sorted by C1's application argument. For contraction, f = λx:L.b with b ⇒ c. Use the function induction at λx:L.c and the argument induction at d. By B2 we get c : E under x:L, a sorted Πx:L.E, and L ≡ A, E ≡ B. Convert d to L, sorted by B2. By B1 the target c[d/x] has type E[d/x]. This is convertible to B[d/x] and hence B[a/x]. Convert at that sorted type.")
text("Iterate C3 for ↠. Finally R implies D by typing induction. At a type reduction use C1. A bare sort stays fixed. Otherwise subject reduction sorts the new type for conversion.")
refs(proof("Type correctness", "Regular", 141), proof("Declaration", "Subject", 48),
     proof("Contraction", "Subject", 86), proof("Parallel preservation", "Subject", 98))
end()

page(8, "Appendix D   /   The induction in R")
title("A variable may have a reduced type")
section("Lemma D1   /   Extending a renaming")
text("A renaming ρ from Γ to Δ is admissible if Δ is valid in R and each x:A in Γ has some W with Aρ ↠ W and Δ ⊢R ρ(x) : W. Here ρ(x) is a variable. Use fresh names, lifting ρ across a binder by fixing its new variable. If Aρ ↠ D and Δ ⊢R D : s then the lift from Γ,x:A to Δ,x:D is admissible.")
text("Indeed the new context is valid by start and weakening. For x use W = D and start. For old variables weaken their proofs by D and keep the same reductions. We need no proof of x:Aρ. We do not use exact transport to change the declaration in R.")
section("Lemma D2   /   The simultaneous statement")
text("Let G(Γ,m,T) mean that for every admissible ρ from Γ to any Δ, mρ at Tρ handles requests in Δ as on page 2. Assume the fixed-context application implication on page 3. From Γ ⊢R m : T we obtain G(Γ,m,T). In addition, if m = Πx:A.B then some rule (s,t,u) satisfies")
eq("G(Γ,A,s)      G((Γ,x:A),B,t).")
text("Induct on the R derivation. Axioms and variables are fixed under reduction, so use validity and admissibility. Weakening restricts ρ. For the extra product conclusions restrict the renamings in those statements too, dropping the inserted variable and keeping x in the codomain. For a last type reduction T ↠ C join Tρ ↠ Cρ with Tρ ↠ W from the answer, reducing its assigned W to the join. Keep both extra conclusions. At application use the implication in Δ on the two inductions at ρ, since renaming commutes with instantiation.")
text("At product formation the two inductions give the extra conclusions. Any request on the product gives Aρ ↠ X and Bρ ↠ Y. The first induction returns X ↠ D with Δ ⊢R D : s since s is fixed. By D1 use the second induction at the lift to obtain Y ↠ F with Δ,x:D ⊢R F : t. Form Πx:D.F at u.")
text("At abstraction take the two extra conclusions from the product induction. A request gives Aρ ↠ X and bρ ↠ y. Get D as above. Use the body induction at the D1 lift to obtain y ↠ z, Bρ ↠ E and Δ,x:D ⊢R z : E. Use G((Γ,x:A),B,t) at the same lift for Bρ ↠ E. Its answer gives E ↠ F with Δ,x:D ⊢R F : t. Reduce the assigned E to F, form Πx:D.F at u and abstract. The returned type is below Πx:Aρ.Bρ. This completes D2. Use identity in the valid source context to recover the claim on page 3.")
refs(proof("Renamings", "Root", 60), proof("Extension", "Root", 84), proof("Products", "Root", 125),
     proof("Abstraction", "Root", 133), proof("Extra conclusions", "Root", 174))
end()
c.save()
