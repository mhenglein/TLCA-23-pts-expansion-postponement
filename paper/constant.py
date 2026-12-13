"""The first argument of K. Requires ReportLab and the fonts in layout.py."""
from layout import end, eq, gray, link, page as header, proof, section, setup, text as paragraph, title

c, repo, sources = setup("one-unused-binder.pdf", "One unused binder",
                         "06149d4e3b90e08d5c1ddfa5094785f1c83fca9d")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf"
prior = ("https://github.com/jiamo/lambda-computability/blob/"
         "5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansion.lean#L349-L357")


def page(i, name):
    header(i, name, total=7)


def text(s):
    paragraph(s, size=12, leading=15.1, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)

page(1, "The open question")
title("One unused binder")
text("Give a function its first argument. The function returns it unchanged under a fresh binder. Can that single step break a typing proof that uses only reductions?")
eq("K = λz:B.λd:s.z<br/>K b → λd:s.b")
section("Theorem")
text("Let R be pure type system typing with reduction of assigned types in place of conversion. Write ↠ for zero or more compatible β contractions. Expansion postponement (EP) asks whether ordinary conversion can always be replaced by reductions and at most one final expansion of the type. Historical EP for all pure type systems is equivalent to the following test over all such systems, contexts Γ, sorts s and terms B, b, T. Choose z and d fresh.")
eq("If Γ ⊢R K b : T, then for some U, T ↠ U and Γ ⊢R λd:s.b : U.")
text("No sorting premise is imposed on T. One fixed countable system suffices for the test. The test remains open. The key is to use a fresh sort s so that typing λd:s.b forces a particular sort for the type of b. This supplies the missing product in the general abstraction rule. The three appendices give the inversion, reflection and coding details.")
section("Why the answer must allow a different type")
text("Take just e:e and the product rule (e,e,e). Put B = (λu:e.e) e and declare x:e. We have B:e and B ↠ e. The variable cannot have type B in R. Its only type is e. Nevertheless K x has type Πd:e.B. To see this, choose s = e and reduce only the first domain of the type of K.")
eq("K : Πz:B.Πd:e.B<br/>K : Πz:e.Πd:e.B<br/>K x : Πd:e.B")
text("After the contraction, λd:e.x has type Πd:e.e. It cannot have type Πd:e.B in R. Introduction would require a type of x reducing to B. But the only possible type e cannot move. One final expansion works because Πd:e.B has an R sort and reduces to Πd:e.e.")
section("The strict mismatch")
text("If b has R type B, the exact type T always works. Invert application and lambda introduction. The latter types λd:s.z at some F under z:B. The argument is used at a domain reduced from B and the assigned codomain G reduces from F. Substitute b for z in the original body proof. Its type F[b/z] reduces to G[b/z] and then to T.")
text("The earlier criterion in jiamo’s Lean development tests every one-step reduction of a subject typed at a sort. Here the reduction has a fixed shape and position.")
refs(proof("Root test", "ConstantCall", 40), proof("Theorem", "ConstantTable", 75),
     proof("Example", "ConstantTest", 89), proof("Exclusion", "ConstantTest", 102),
     proof("Exact match", "ConstantTest", 26), link("Prior result", prior))
end()

page(2, "Proof of the equivalence")
title("Where an expansion can get stuck")
section("Rules and orientation")
text("Fix any sorts, axioms p:q and product triples (p,q,r). D and R share these rules. An axiom holds in the empty context. A sorted declaration allows its fresh variable and weakening. A product Πx:A.B has sort r given A:p, B:q under x:A and the triple. To introduce λx:A.b at this product, type b:B under x:A and give the product a sort. Application at that product requires an argument a:A and returns B[a/x].")
text("D also changes an assigned type C to any sorted B with B ≡ C. Here ≡ is β conversion, including in annotations, modulo bound names. R only changes C to a reduct, without a sort check. Historical EP asks for every Γ ⊢D m:B to have a final proof, meaning Γ ⊢R m:B or the following premises.")
eq("Γ ⊢R m:C,  Γ ⊢R B:q,  B ↠ C.")
text("Pollack and Poll use this direction. The TLCA display instead sorts C and shows C ↠ B. That rule adds nothing to reduction. The judgment x:B in the example on page 1 is derivable in D and fails with the printed replacement.")
section("EP implies the root test")
text("R is sound in D. A type reduction is justified by ordinary correctness of types and subject reduction, since a bare sort cannot change. Apply ordinary subject reduction to K b → λd:s.b. EP at T now gives the required result by reading its last step.")
section("The converse needs one lemma")
text("Suppose the root test holds in every system. Page 3 proves the following lemma in R, with the context implicit. If b:C, B:q and B ≡ C, there is an E with b:E, E:q and E ≡ B.")
text("Induct on any D proof to get R at a reduct of its type. Sort targets stay exact. Thus axioms, start, weakening and product formation carry over. At conversion join the inferred type with the new target by confluence and reduce to the join. At application the inferred product has reduced domain and codomain. Join its domain with the inferred argument type. Reduce both to match, leaving the codomain unchanged. Substitution preserves its path from the old codomain.")
text("At abstraction the product premise still gives Πx:A.B its sort in R. Invert formation to get A:p, B:q and the triple. Under x:A the body has type C below B. The lemma supplies E, so use the same triple to form Πx:A.E. Abstract and reduce the assigned codomain to a common reduct of E and B.")
text("The induction is complete. For an original target B that is a sort, the inferred proof is exact. Otherwise ordinary correctness gives B a D sort. Apply the proved result to this sorting to get the R premise for one last expansion.")
refs(link("Printed rule", sheet), link("Poll, Thm 2 and Problem 5", poll + "#page=4"),
     proof("Soundness", "Subject", 130), proof("Induction", "Repair", 37),
     proof("Last step", "Repair", 30))
end()

page(3, "The missing sort")
title("Making one sort compulsory")
section("A surrounding application")
text("Set W = Πd:s.B and H = λw:W.s. In any system the root test implies this application test. For all Γ, s, B, b and sorts p, if the left side has R type p in Γ, the right has some R sort there. In fact we obtain p.")
eq("H (K b) → H (λd:s.b)")
text("Invert an R typing of the left side at a sort p. We have H:Πw:L.Y and K b:L with Y[K b/w] ↠ p. The root test gives λd:s.b a type L′ below L. Reduce just the domain of H and apply. The new result Y[(λd:s.b)/w] reduces from Y[K b/w]. Confluence joins it with p, hence it reduces to p. In the converse we need only some output sort.")
section("Proof of the lemma on page 2")
text("Take b:C, B:q and B ≡ C in the original system. Adjoin a fresh sort s, the axiom s:s and just three triples. Every original proof still works.")
eq("(s,q,s)  (q,s,s)  (s,s,s)")
text("The first triple forms W:s. Weaken W:s under z:B and the variable z:B further under d:s. Thus λd:s.z has type W there. The second triple allows the outer introduction of K:Πz:B.W. The third gives H:Πw:W.s. Join B and C by confluence. Reduce only the first domain of K to this join and reduce the type of b to match. Hence K b:W and H (K b):s.")
text("By the application test H (λd:s.b) has an R sort. Invert the application and both lambdas. If the argument was used at type L, its introduction product Πd:s.F reduces to L. The domain W of H also reduces to L. Thus F ≡ B under d:s, and we have b:F there. The product Πd:s.F was sorted. Since the only sort of s is s, the three triples leave just two possible sorts of F, namely s and q.")
text("Substitute s for d using s:s. Ordinary substitution of an argument at the exact domain works in R by induction on the proof. We get b:E, E ≡ B and E sorted at s or q, with E = F[s/d].")
section("Removing the fresh sort")
text("Call syntax old if it omits the fresh sort. In an old context every R assignment to an old subject has an old type and holds in the old system. Induct on the proof. Old axioms and declarations stay old. In a product the input sorts are old by induction. No new triple applies. At abstraction use induction on the body first. Its type is old, so induction applies to the product. Shifting, substitution and reduction preserve old syntax, covering weakening, application and reduction.")
text("Apply this first to b:E, then to the sorting of E. Only q remains. Map s back to q in the conversion path. This proves the lemma in the old context.")
refs(proof("Application", "ConstantCall", 52), proof("Input", "ConstantCall", 87),
     proof("Inversion", "ConstantCall", 110), proof("Substitution", "Regular", 91),
     proof("Reflection", "Guard", 128), proof("Lemma", "ConstantCall", 152))
end()

page(4, "A fixed specification")
title("One system suffices")
text("A table t consists of finite lists of pairs and triples of natural numbers. Give Ω a sort (t,i) for every table t and number i. Use exactly the listed axioms and product rules within each table, tagging all entries with t. Add one sort e, the axiom e:e and all triples (p,e,e), even for p = e. The two relations are decidable by finite list operations.")
section("Transferring the application test")
text("Suppose the root test holds in Ω. Then so does the application test on page 3. Take any instance of the latter in any system. Its input is an R sorting of H (K b). Keep only the axiom and product entries in this finite proof. The same tree works since no other typing rule consults the specification.")
text("Number the finitely many names in those entries, the context and the target H (λd:s.b). Give unlisted names a spare number. Use the input sort as a default when decoding. Classical equality suffices for arbitrary sorts. Tag the numbered proof with its table. Renaming sorts commutes with substitution and β reduction, so the input remains valid. Both terms retain exactly their displayed form. The test in Ω supplies an R sorting of the translated target.")
text("Keep just the selected table, sending all other tags and e to a fresh sort r. The new specification has the table on natural numbers, r:r and the triples (p,r,r) for every p. This map preserves all entries. A whole discarded triple becomes (r,r,r). The target and context contain no r. Reflection on page 3 applies unchanged since every extra triple has a fresh input. Decode the remaining proof. Every entry returns to an original entry. The context and target return exactly.")
text("Thus the application test holds in every system, including the extensions on page 3. This proves universal EP. The converse follows by applying EP to Ω. Finite systems also suffice as a family. Instead of tagging, use a finite initial segment containing every used number and 0. EP for this finite table gives its application test. Decode the resulting proof as above.")
section("A single position in a closed term")
text("Write ΠΓ for products over the declarations, oldest first. In Ω define")
eq("M(T) = (λv:e.e) (ΠΓ.Πx:T.e).")
text("For T = H (K b) and U = H (λd:s.b), it suffices to ask whether M(T):e in R implies M(U):e in R, both in the empty context. From Γ ⊢R T:p form the products using (p,e,e) and its analogues for the sorted declarations. Apply the erasing lambda. Conversely invert the changed application. Its domain e cannot reduce. Peel the products to recover an R sort for U in Γ. EP implies this closed test by ordinary subject reduction. Both terms contract to e in one head step. The question about the internal step remains open.")
refs(proof("Coding", "FiniteTable", 156), proof("Return", "Universal", 70),
     proof("Transfer", "ConstantTable", 48), proof("Closed test", "ConstantTable", 66),
     proof("Packing", "Erasing", 96), link("Sources", sources))
end()
page(5, "Appendix A   /   Inversion")
title("What survives a type reduction")
text("Use R throughout. Bound names are fresh and terms are taken up to renaming. The two β facts used here hold by induction on a path. A sort reduces only to itself. A product reduces only to a product with its two components reduced. At transitivity compose the respective component paths. A β step cannot contract a product at its root.")
section("Context and substitution")
text("Each declaration has a sort in its preceding context. Induct on the proof. Start and weakening give the latest sorting and a proof in the prefix. For products and applications take the first premise, for abstraction its product premise and for reduction the earlier proof. Axioms have empty context. Thus every declaration and every axiom is available by start and weakening.")
text("First, any typing of Πx:A.B gives a sorting of A. Induct on that typing. Formation gives it, weakening transports it and type reduction leaves the subject unchanged. No other rule fits.")
text("For substitution, send each variable to a term of its exact substituted declaration type in a valid context. Induct on the given proof. Use the images for start, restrict the map at weakening and use a weakened axiom at a sort. At products, transport the domain proof, then extend the map by the new variable and weaken all older images. At abstraction transport the product first. Its domain sorting just proved lets us extend the map for the body. Apply each original rule. Application uses composition of capture-free substitution. A type reduction remains a reduction after substitution by induction on its path, using composition at β. This proves transport.")
text("In particular one may insert a sorted declaration just before a binder. Weaken the binder’s domain sorting, then use transport with all variables unchanged. One may also discharge the last binder with an actual argument of its declared type.")
section("Generation in the same context")
text("For any assigned T we obtain the following conclusions by induction on the R proof.")
text("A sort has an axiom to T. A product Πx:A.B has T = r, with A:p and B:q under x:A for some triple (p,q,r). An abstraction λx:A.b has b:F under x:A and a sorted Πx:A.F reducing to T. An application f a has f:Πx:L.Y and a:L with Y[a/x] ↠ T.")
text("At each matching rule take its premises and a reflexive path. At type reduction append the path in the last two cases. In the first two the preceding assigned type is a sort, so it stays exactly the same. At weakening transport the recovered premises, inserting the declaration before any binder as above. Fresh renaming preserves instantiation and the paths. All remaining rules have a different subject constructor.")
refs(proof("Domain", "Regular", 12), proof("Transport", "Regular", 77),
     proof("Under a binder", "Regular", 99), proof("Product", "Pair", 54),
     proof("Lambda", "Repair", 64), proof("Application", "Pair", 33))
end()

page(6, "Appendix B   /   Reflection")
title("Why the extra sort cannot escape")
section("The same product rule")
text("On page 2 the product induction returns the original sort r. Appendix A gives p,q with (p,q,r), A:p in Γ and B:q in Γ,x:A. Choose these particular premises. Page 3 uses just q in its extension. There, generation on Πd:s.F gives a triple (i,j,k) with s:i and F:j under d:s. The fresh axiom is the only one starting at s, so i = s. Exactly (s,q,s) and (s,s,s) start there. Hence j is q or s. This is local to s and assumes no uniqueness for old sorts.")
text("Both W and the introduced product reduce to the same argument type L. Product inversion on those two paths gives convertible codomains. Discharge d by s. The subject b and B do not mention d. Thus b:E and E:j are in the original context in the extended system.")
section("Simultaneous reflection")
text("Let r be a fresh sort. Suppose an extension retains the old entries, adds only r:r as an axiom, and each new triple has r in its first or second position. Call a context or term old if none of its sorts is r. Renaming variables preserves and reflects oldness. Substitution of old terms into old syntax preserves it by structural induction, lifting the substitution under each binder. Thus every reduct of old syntax is old by path induction, using substitution for β.")
text("Induct on an R proof with old subject and context. Prove together that the assigned type is old and the whole judgment holds in the old system. An old sort forces an old axiom. At start, the last declaration is old, so apply induction to its sorting. At weakening, the removed declaration and the earlier subject are old. Apply both inductions and weaken again.")
text("At a product, apply induction to each component. Both input sorts are old, so the triple is old and its result is old. At a lambda, induction on the body gives an old type. The introduction product is now old, so induction supplies its sorting. At application, induction gives an old product for the function and the exact domain for its argument. Instantiate its old codomain. At reduction apply induction, then use preservation of oldness and the identical path. There is no conversion case.")
text("For page 3 take r = s. Apply this result to b:E, then to E:j. Now j must be q. The same triple chosen on page 2 can be reused to introduce the original lambda.")
section("A version using only final judgments")
text("Equivalently, in every system with s:s and (s,q,s), require that a final proof of b:B and an R proof of B:q give a final proof of λd:s.b at W = Πd:s.B, with d fresh. EP implies this by passing to D, weakening and abstracting. Conversely in the abstraction case of page 2 we already have B ↠ C. Thus b:B has a final proof in the extension on page 3. The proposed property types λd:s.b at a reduct of W in R. Reduce the domain of H to match and apply it. The recovery above finishes the proof.")
refs(proof("Old substitution", "Guard", 98), proof("Reduction", "Guard", 115),
     proof("Recovery", "ConstantCall", 130), proof("Product repair", "ConstantCall", 159),
     proof("Unused binder", "ConstantCall", 203))
end()

page(7, "Appendix C   /   The fixed system")
title("Transferring exactly one step")
section("Changing sort names")
text("Suppose a map of sorts takes each source axiom and triple to a target entry. Extend it pointwise to terms and contexts. It fixes variables and commutes with all constructors, hence with capture-free substitution by structural induction. It sends a β contraction to a β contraction and every compatible path to a path. No injectivity is required.")
text("Induct on the R proof. Use the mapped axiom at a sort. Start and weakening keep the variable positions and mapped declarations. Use the mapped triple for a product. A lambda still has its mapped body and product premises. At application the mapped instantiation is the instantiation of the two images. At reduction use the mapped path. Thus the mapped assignment is valid. The same syntax map takes H, K and the designated step to the exact instances built from the mapped s, B and b.")
section("Three maps")
text("First keep the entries of the input proof. Combine the lists from the premises, adding the current axiom or product rule when present. Induction shows the proof works with any lists containing these entries. Number the finitely many required names as on page 4, injectively on that set. Map each to its number with the common tag of the resulting table. This preserves every retained entry. Only the input proof is needed at this stage.")
text("Next project Ω to the selected table on natural numbers with the extra sort r of page 4. Strip the selected tag. Map all other codes to r. Selected entries return to the table. Every other table axiom becomes r:r and every other table triple becomes (r,r,r). The shared e:e becomes r:r. The shared (p,e,e) becomes the allowed triple with first input the image of p and both other entries r.")
text("Apply this to the output of the application test. The context and new subject use only the selected tag. After projection both are old for Appendix B. Therefore the assigned sort is old too and its typing holds in the table alone. This excludes r as an answer.")
text("Decode every number, using its original name if listed and the input sort otherwise. Each axiom and triple of the table uses listed names, so this total map preserves all entries. The first paragraph transports the whole proof, even if unlisted numbers occur in it. Only the context and subject must return exactly. They use listed names. Any decoded output sort suffices.")
section("Closing and reopening the context")
text("For T:p, weaken e:e under Γ,x:T. The triple (p,e,e) forms Πx:T.e at e. Repeat for Γ in reverse order using Appendix A. The resulting product has type e, so it can be passed to λv:e.e using (e,e,e). After the selected step invert the application. The lambda domain e can reduce only to e, so its argument still has type e. Invert each product in order. The domain of the last one has some sort in exactly Γ. Thus the closed test implies the application test in Ω.")
refs(proof("Support", "FiniteTable", 47), proof("Translation", "FiniteTable", 74),
     proof("Axioms", "Universal", 33), proof("Triples", "Universal", 44),
     proof("Decoding", "FiniteTable", 106), proof("Opening", "Erasing", 100))
end()
c.save()
