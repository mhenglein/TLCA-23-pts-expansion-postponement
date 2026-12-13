"""Build the four-page note and two appendices at the revision containing the checked theorem."""
from functools import partial
from layout import end, eq, gray, link, page as layout_page, proof, section, setup, text as paragraph, title

page = partial(layout_page, total=6)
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
text("We need just one implication in a fixed context. If f at Πx:A.B and a at A handle requests, then so does f a at B[a/x]. Page 4 proves this. Here is why the other cases go through.")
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
text("To finish the split, write the path in k parallel rounds (Appendix A). A round may contract any subset of current redexes, recursively reducing both body and argument before a chosen contraction. For a round m ⇒ n the triangle lemma gives n ⇒ m⁺. Applied twice it gives m⁺ ⇒ n⁺. Thus development preserves reduction. Induction on k gives U below the k-fold development of y[v/x]. If one of the first k terms v, v⁺, … is a lambda, use the first case. Otherwise page 3 gives the equation at every round, proving the second case.")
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
text("Identity follows by structural induction. Each round gives a β path by induction, using an ordinary root contraction last in the displayed case. Conversely the sequences of rounds contain identity and root contraction. They respect each constructor by using identity on its other child. Thus finite sequences of rounds are precisely ↠.")
section("Substitution in a round")
text("A renaming preserves rounds by induction, fixing the new variable below a binder. In the contraction case renaming the instance is the same as instantiating the renamed body with the renamed argument. This identity follows by structural induction using fresh names.")
text("If b ⇒ c and σ(i) ⇒ τ(i) for each variable i, then b[σ] ⇒ c[τ]. Induct on the round. Variables use their image steps. A binder fixes its variable and weakens all old images by the renaming property. For a contraction use the two inductions and contract. The result is the substitution instance of c[d/x] since substitution under the fresh x followed by instantiation equals instantiation followed by substitution. This last equality follows by induction on c. Iterating gives compatibility of ↠ with substitution in both arguments.")
section("The triangle and its consequences")
text("Development fixes variables and sorts. It recurses through each constructor, except that at a visible redex it returns b⁺[a⁺/x]. If m ⇒ n then n ⇒ m⁺. Induct on the round. A root contraction uses the substitution property on the two induction results. If a visible redex was kept, its head remains a lambda. Contract now using the body and argument inductions. At any other constructor use congruence, even if a new redex has just appeared.")
text("Two rounds from the same term therefore meet in one round each. A rectangular grid of these diamonds joins two finite paths. A zigzag is joined by induction, joining the two paths out of each intermediate point. This gives Church–Rosser.")
text("For k rounds from m to U, induct on k. Zero rounds give identity. If m ⇒ n comes first, U reduces to the (k−1)-fold development of n. Now n ⇒ m⁺. The triangle applied twice preserves rounds under development, so U reduces to the k-fold development of m.")
refs(proof("Parallel substitution", "Beta", 136), proof("Confluence", "Beta", 231),
     proof("Monotonicity", "Development", 8), proof("Counting", "Parallel", 24))
end()

page(6, "Appendix B   /   Structural facts")
title("Typing below a binder")
section("Transport and inversion")
text("For either judgment every derivation gives a valid context by induction. Start and weakening extend the available variables and axioms. At abstraction use the product premise for the outer context. A typed product has a sorted domain. Strip final type changes and carry weakening through to that domain.")
text("In a valid target give each variable an image typed at its substituted declaration. Substitution preserves the judgment by induction on the proof. Start uses its image. Weakening restricts the images. Under a binder fix the new variable and weaken the older images by its substituted domain, sorted by the domain induction or inversion on the substituted product premise. Application uses substitution composition. Both type-change rules use compatibility from Appendix A. This gives exact instantiation and insertion of a sorted declaration below a binder.")
text("For a product, strip type changes until formation. For a lambda do the same until abstraction. Carry weakening through each step, inserting below the binder for the body. Thus in R a typed product has the two original sorted components and rule, and a lambda has its original body and product premises with the introduced product reducing to the assigned type. In D replace reduction by convertibility. Binder shapes persist under reduction and paths project onto their components since no root contraction applies.")
section("Ordinary type correctness and subject reduction")
text("If Γ ⊢D m : A, either A is a sort or it has a sort. Induct on typing. Axiom and product end at sorts. Start weakens the declared type proof. Weakening transports the alternative. Abstraction and conversion keep a formation premise. At application the function type is a product, hence sorted by induction. Instantiate its sorted codomain.")
text("A sorted declaration may change to a sorted reduct in D. Use transport by the identity, converting the new variable back to its old, sorted type. Now induct on D for one parallel round on the subject. For weakening the round pulls back along the variable shift by induction on syntax. Variables and sorts stay fixed. At a product or lambda use the inductions and change the declaration as above. Convert the lambda back at its old product. A final conversion can be repeated.")
text("At application with function type Πx:A.B and argument a, B[a/x] is sorted as above. Use the component inductions and convert back to it. For a root contraction first apply these inductions keeping the lambda. Invert that lambda. Join its introduced product with Πx:A.B. The domains are convertible, so convert the reduced argument at the sorted annotation. Instantiate the body. The codomains are convertible too, so conversion gives B[a/x]. Iterate for ↠. Finally R implies D by induction. At type reduction a bare sort is unchanged. Otherwise subject reduction sorts the new type for conversion.")
refs(proof("Transport", "Regular", 77), proof("Inversion", "Repair", 64),
     proof("Type correctness", "Regular", 141), proof("Parallel preservation", "Subject", 98))
end()
c.save()
