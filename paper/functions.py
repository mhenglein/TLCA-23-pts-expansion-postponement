"""Build the four-page note at the revision containing the checked theorem."""
from layout import end, eq, gray, link, page, proof, section, setup, text as paragraph, title

c, repo, sources = setup("passing-a-lambda.pdf", "Passing one lambda to another",
                         "ce97d0fcf423bf45f247dcfc8b9449eb9b4fdecd")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=2"


def text(s):
    paragraph(s, size=12, leading=15.3, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "Result and example")
title("Passing one lambda to another")
text("Can all type expansions wait until the last step? It suffices to look at calls that pass one lambda to another. We can even require the argument to have the exact type written on the binder. The first substitution then works immediately. The issue is how to follow later reductions that this substitution makes possible.")
section("The two questions")
text("Fix any pure type specification. It gives sorts, axiom pairs and product triples. Write ↠ for zero or more β contractions anywhere, including under binders and in annotations. Say n is below m if m ↠ n. Substitution avoids capture. Work up to renaming of bound variables. Ordinary typing D permits conversion. Typing R permits only reductions of the assigned type. Page 2 gives the rules.")
text("Historical expansion postponement (EP) asks for the following implication. Both premises of the optional last expansion must be proved in R.")
eq("Γ ⊢D m : A implies Γ ⊢R m : A<br/>or Γ ⊢R m : B and Γ ⊢R A : s with A ↠ B.")
text("The printed TLCA 23 sheet sorts B and requires B ↠ A. This duplicates reduction. As a replacement for conversion it is false. The result below concerns the historical formulation of Pollack and Poll.")
section("Theorem   /   A test for each specification")
text("For all contexts, terms and sorts, test the following implication. Take d = λy:X.c and assume")
eq("Γ,x:L ⊢R b : B      Γ ⊢R Πx:L.B : s      Γ ⊢R d : L.")
text("For every b[d/x] ↠ U there must be V and T such that")
eq("U ↠ V      B[d/x] ↠ T      Γ ⊢R V : T.")
text("EP holds exactly when this test always succeeds. In particular EP holds if no result sort of a product rule is a domain sort of any product rule. No normalization or uniqueness hypothesis is needed. The general test remains open.")
section("An example that needs the last expansion")
text("Take distinct sorts o and i, the sole axiom o:o and the sole product rule (o,o,i). The rule condition holds. In context x:o the type A = (λy:o.y) o has sort o in R and reduces to o. Thus conversion and one historical expansion each give x:A. A variable can only receive a reduct of its declaration in R. So x can only have type o by the printed rules.")
refs(proof("The test", "Functions", 93), proof("Equivalence", "Functions", 155),
     proof("Example", "Functions", 209), link("TLCA 23", sheet), link("Poll, p. 1", poll),
     link("Source notes", sources))
end()

page(2, "Typing and the proof strategy")
title("How to keep the subject unchanged")
text("Terms are variables, sorts, applications, lambdas and products. Use the same judgment throughout each rule. Contexts grow by fresh declarations. Put Δ = Γ,x:A.")
eq("Axiom      ⊢ s : t in the empty context for an axiom (s,t).<br/>Start      Γ ⊢ A : s gives Δ ⊢ x : A.<br/>Weaken      Γ ⊢ m : T and Γ ⊢ A : s give Δ ⊢ m : T.<br/>Product      Γ ⊢ A : s and Δ ⊢ B : t give Γ ⊢ Πx:A.B : u for a rule (s,t,u).<br/>Abstract      Δ ⊢ b : B and Γ ⊢ Πx:A.B : s give Γ ⊢ λx:A.b : Πx:A.B.<br/>Apply      Γ ⊢ f : Πx:A.B and Γ ⊢ a : A give Γ ⊢ f a : B[a/x].")
text("D can change B to a β-convertible A if Γ ⊢D A : s. R can change B to A when B ↠ A with no sorting premise. Both admit substitution at the exact declared type by induction on typing, weakening the images under each binder. We use Church–Rosser and ordinary subject reduction. Ordinary type correctness gives that a type in D is a sort or has a sort. Hence R implies D. At type reduction a bare sort is unchanged, and otherwise subject reduction sorts the new type for conversion.")
section("Necessity")
text("Substitution gives Γ ⊢R b[d/x] : B[d/x]. Pass to D, reduce the subject to U, apply EP, and omit any last expansion. This gives the test with V = U.")
section("Sufficiency   /   The bridge back to EP")
text("Say m at T handles requests in Γ if every m ↠ u admits u ↠ v and T ↠ w with Γ ⊢R v : w. Assume the test. Pages 3 and 4 prove that every R judgment handles requests. We explain first why that suffices.")
text("Induct on D to give the original subject an R type below its requested type. Axiom, start, weakening and product follow directly since sorts cannot reduce. At conversion join the returned and requested types by Church–Rosser. At application the returned product has both components reduced. Join its domain with the returned argument type, reduce the assigned types accordingly and apply. Substitution preserves the codomain reduction.")
text("At abstraction the induction gives Πx:A.B at its original sort, and b at some E below B. Product inversion gives B at a sort under x:A. Ask that judgment to follow B ↠ E. Its answer F below E has the same sort. Reduce the body type to F, form Πx:A.F and abstract. Finally, if the original target is a sort it is unchanged. Otherwise apply the completed induction to its typing at a sort. This supplies the missing R premise for one final expansion.")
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
text("To finish the split, write the path in k parallel rounds. A round may contract any subset of current redexes, recursively reducing both body and argument before a chosen contraction. For a round m ⇒ n the triangle lemma gives n ⇒ m⁺. Applied twice it gives m⁺ ⇒ n⁺. Thus development preserves reduction. Induction on k gives U below the k-fold development of y[v/x]. If an iterate of v before round k finishes is already a lambda, use the first case. Otherwise page 3 gives the equation at every round, proving the second case.")
text("For example with ★:★ and (★,★,★), take y = x ★ and v = λw:★.w. Both terms are normal. Their instance reduces to ★, which separate developments cannot produce.")
section("The application implication")
text("Suppose f at Πx:A.B and a at A handle requests. Take f a ↠ U. Until the first outer contraction the two components reduce separately. If there is none, follow each component request, join the two returned domains as on page 2 and apply. Otherwise")
eq("f ↠ λx:L.y      a ↠ v      y[v/x] ↠ U.")
text("We will request some λx:L.b from f and some reduct of v from a. Let the argument answer be d at W below A. The first function answer is a lambda at a product whose domain A′ is below A. By lambda generation its annotation reduces to A′, so L ↠ A′. Join A′ and W at Z. Now ask the original function hypothesis for λx:Z.b. This request needs no typing at Z. Its answer is a lambda λx:K.z with b ↠ z and W ↠ Z ↠ K. Thus d has type K in R.")
text("Generation gives z:E under x:K and a sorted Πx:K.E in R. Indeed, strip final reductions and transport weakening below the binder. The assigned codomain C satisfies E ↠ C by generation and B ↠ C by the function hypothesis.")
text("If the split gives y′ and v′, request b = y′ and the argument v′. Then U ↠ z[d/x]. Exact substitution types this term at E[d/x]. Reduce to C[d/x], below B[a/x].")
text("Otherwise request b = y and a lambda below v. Its answer d is still a lambda. Join U and z[d/x] at J, both being below y[v/x]. Apply the test on page 1 to z, K, E, d and the path to J. The returned subject is below U. Join its type, below E[d/x], with C[d/x]. The join is below B[a/x]. This proves the implication.")
section("Why the rule condition works")
text("In the test d is a lambda, so its R type L is a product. Formation of Πx:L.B gives a triple (u,t,s) with L of sort u. Inverting this typing of L gives a triple (p,q,u). If no such pair exists the test holds vacuously. With such pairs the test remains to be proved or refuted in general.")
refs(proof("Parallel bound", "Delay", 11), proof("Matching", "Functions", 106),
     proof("Application", "Functions", 131), proof("Rule condition", "Functions", 194),
     proof("Example", "Functions", 236))
end()
c.save()
