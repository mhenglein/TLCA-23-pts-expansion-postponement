"""The first argument of K. Requires ReportLab and the fonts in layout.py."""
from layout import end, eq, gray, link, page, proof, section, setup, text as paragraph, title

c, repo, sources = setup("one-unused-binder.pdf", "One unused binder",
                         "06149d4e3b90e08d5c1ddfa5094785f1c83fca9d")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf"
prior = ("https://github.com/jiamo/lambda-computability/blob/"
         "5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansion.lean#L349-L357")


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
text("No sorting premise is imposed on T. One fixed countable system suffices for the test. The test remains open. The key is to use a fresh sort s so that typing λd:s.b forces a particular sort for the type of b. This supplies the missing product in the general abstraction rule.")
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
text("Write W = Πd:s.B and H = λw:W.s. For now s is any sort. The root test implies that the step below preserves R sorting. Call this implication the application test.")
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
c.save()
