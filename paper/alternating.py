"""Build the alternating-products note with the dependencies in paper/README.md."""
from layout import end, eq, gray, link, page as header, proof, section, setup, text as paragraph, title

c, repo, sources = setup("alternating-products.pdf", "Alternating product rules",
                         "45a9809915e49832e19248f21d802702125ff504")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf"


def page(i, name):
    header(i, name, total=5)


def text(s):
    paragraph(s, size=12, leading=15.1, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "The theorem")
title("Alternating product rules")
text("Can every expansion of an assigned type wait until the end of a typing proof? For the systems below, yes. The key is to allow one type to have two different colours. Whenever that happens, the type reduces to a finite tree of products and sorts.")
section("Theorem")
text("Colour the sorts of any pure type system red or blue. Suppose each product rule (p,q,r) satisfies")
eq("colour(p) ≠ colour(r) = colour(q).")
text("Then historical expansion postponement holds. Axioms are arbitrary. The rules may be cyclic, infinite or multivalued. No normalization hypothesis is needed.")
section("The exact conclusion")
text("Write ↠ for zero or more compatible β contractions, including in annotations, and ≡ for conversion. Ordinary typing D allows a change from B to any convertible A with a sort. Typing R allows only a change from B to A when B ↠ A, without a sort check. Page 2 gives the shared rules.")
text("For every Γ ⊢D m:A we obtain Γ ⊢R m:A or one final expansion with all three premises")
eq("Γ ⊢R m:B,     Γ ⊢R A:s,     A ↠ B.")
text("This is Pollack and Poll’s direction. The TLCA sheet instead sorts B and prints B ↠ A. That step is redundant in R and its replacement for conversion is false.")
section("A type with two different sort colours")
text("Take sorts a and b of different colours. Allow all four axioms and just (a,b,b) and (b,a,a). Write")
eq("G = Πx:a.b,   l = λx:a.b,   f = λg:G.g a.")
text("Use a:a and b:b for G:b, then a:b and b:a for G:a. To see l:G, use the body typing b:b and the first formation. For f, use G:a and b:b with rule (a,b,b) to sort Πg:G.b at b. Since g:G accepts a:a, we have f:Πg:G.b. Thus f l:b in R and f l ↠ l a ↠ b.")
text("In context x:a, ask for x at A = (λz:b.a) b. We have A:a in R by (b,a,a), and A ↠ a. Ordinary conversion works, as does one final expansion. The only R type of x is a, by its declaration and irreducibility. This also separates the printed rule.")
text("The diagonal rule (★,★,★) cannot satisfy the theorem. The unrestricted historical question remains open.")
refs(proof("Theorem", "RuleColour", 76), proof("Example", "ColourConflictTest", 48),
     link("Printed rule", sheet), link("Poll, Problem 5", poll + "#page=3"),
     link("Pollack, Table 6", sources + "#which-way-does-the-arrow-go"))
end()

page(2, "The argument test")
title("Two classes that test each other")
section("Shared rules")
text("An axiom holds in the empty context. A fresh declaration with a sorted type permits its variable and weakening. Given Γ ⊢ A:p and Γ,x:A ⊢ B:q, the rule (p,q,r) forms Γ ⊢ Πx:A.B:r. Abstraction at this product requires both b:B under x:A and a sorting of the product. Application to d:A gives B[d/x]. Use capture-free substitution and identify bound names up to renaming.")
section("Testing a term against a class K of triples")
text("A term m at T in Γ handles reductions if")
eq("for every m ↠ v, some w, C satisfy v ↠ w, T ↠ C and Γ ⊢R w:C.")
text("Call (Γ,m,T) legal here if Γ ⊢D m:T and Γ ⊢D T:s for some s. Write F(K) for the legal triples passing the following test for all choices.")
text("Start with a map of variables from Γ into any R-valid Δ preserving every D and R judgment of Γ. In an R-valid context each declaration type has an R sort in its preceding context. Rename m and T by this map. Append any finite list of arguments, including none. At each step choose a D-sorted product Πx:A.B convertible to the current type. Take Δ ⊢D d:A with (Δ,d,A) in K. Apply the current term to d and continue at B[d/x]. The final term must handle reductions at every type convertible to the ending type.")
text("If F(K) = K, every R judgment handles reductions, by the appendix. Page 4 uses this fact on a type occurring in the product premise of abstraction. The subject of the final judgment never changes.")
section("Two bounds")
text("Enlarging K makes the test harder. So F reverses inclusion and G(K) = F(F(K)) preserves it. Take L to be the intersection of all J with G(J) ⊆ J and put U = F(L). For each such J, G(L) ⊆ G(J) ⊆ J. Thus G(L) ⊆ L. Applying G shows that G(L) is itself among the classes intersected. Hence G(L) = L, and G(U) = U as well. In particular")
eq("L = F(U),     U = F(L),     L ⊆ U.")
text("We need only colour the triples in U outside L. We will show that an argument from this difference always has the opposite colour from the starting triple, whenever both belong to the difference. Page 4 combines the bounds using that fact.")
text("OpenAI’s normalization proof, Proposition 22, also uses opposite signs at products. Here the tests operate on typed terms without taking their normal forms.")
refs(proof("Judgments", "Rules", 69), proof("Lists", "Spines", 18),
     proof("Class test", "Spines", 34), proof("Bounds", "Alternating", 34),
     link("Tarski, Theorem 1", "https://people.csail.mit.edu/carroll/probSem/Documents/Tarski.pdf#page=2"),
     link("Signed fixed points", sources + "#alternating-classes-of-arguments"))
end()

page(3, "The two tree lemmas")
title("When a type has two colours")
section("A tree cannot distinguish the tests")
text("A tree is a sort or a product of two trees. It is normal and unchanged by renaming or substitution. By confluence a term convertible to it reduces to it.")
text("In any specification, if a list starts at a type reducing to a tree, every list over U is already over L. Induct on the tree. The empty list works and a sort permits no argument. At a product tree Πx:D.E the first chosen product Πx:A.B reduces to it. Hence A ↠ D and B ↠ E.")
text("The argument triple at A belongs to U, so it passes against L. To show it belongs to L, test against U after any allowed renaming. The renamed type still reduces to D. By induction on D the requested list is over L. This supplies the answer. The tail of the original list starts at B[d/x], which reduces to E since E is closed. Use induction on E.")
text("It follows that any member of U whose type reduces to a tree belongs to L. Apply the list result after each renaming. No argument was assumed to normalize.")
section("A colour conflict forces a tree")
text("Now assume the product condition. Compare any two D assignments T and V to the same subject m. At least one of these clauses holds.")
text("1. T ≡ V.<br/>2. T ≡ p and V ≡ q for sorts p,q. If their colours differ, m reduces to a tree.<br/>3. m ↠ λx:A.b, T ≡ Πx:A.B and V ≡ Πx:A.C, with the same comparison for b at B,C.")
text("The comparison survives conversion of assignments, prefixing a subject reduction and simultaneous substitution. Induct on the clauses. The tree stays fixed and substitution lifts under the binder in clause 3. At opposite literal sorts only clause 2 can hold.")
text("Prove the comparison by induction on m, using ordinary generation up to conversion. A variable has a unique declaration. A sort is a tree. For a product whose output colours differ, both pairs of input colours differ since there are only two colours. Induction gives trees for both components in their original contexts. Form the product tree. Equal output colours need no tree. A lambda uses clause 3 on its body.")
text("At g d compare the two product types of g. Convertible products have convertible codomains by joining and projecting. Clause 2 is impossible. In clause 3 expose the lambda and contract. Project the product conversions to the codomains and substitute d in both the body comparison and those conversions. Prefix the subject steps just taken.")
section("Combining the two lemmas")
text("If two convertible subjects have sorts of opposite colours, take a common reduct. Ordinary subject reduction gives both sorts there. The comparison forces a tree, so both subjects reduce to that tree.")
refs(proof("Lists", "TreeGap", 17), proof("Exclusion", "TreeGap", 52),
     proof("Comparison", "ColourConflict", 27), proof("Conflict", "ColourConflict", 109))
end()

page(4, "Completing the proof")
title("Keeping one colour through a list")
text("For a triple in U outside L, choose the colour of any sort of any D-sorted representative convertible to its type. Legality supplies one. Two different colours would force a tree by page 3, which is impossible at this triple.")
section("How the colour moves")
text("After renaming, the initial sorting still holds. At each intermediate type T keep one representative X ≡ T with a sort of the starting colour. Join X and the chosen product Πx:A.B at Πx:D.E. By subject reduction that product retains the chosen sort. Invert formation. D has a sort of the opposite colour, and under x:D the type E has a sort of the starting colour.")
text("The actual argument d:A also has type D by ordinary conversion. Thus E[d/x] has its original sort and represents B[d/x]. Continue with this representative. A has representative D. So any argument in U outside L has opposite colour to the starting triple. Intermediate types need no unique colour.")
section("One fixed point")
text("Take K to be L together with the red triples in U outside L. Members of L pass against K since K ⊆ U. A red triple in K outside L passes against L. Every K list for it uses only L, since no red addition can occur. Thus K ⊆ F(K).")
text("Conversely F(K) ⊆ F(L) = U. Any member outside K would be blue. Every U list for it uses only K, since each argument outside L must be red. It therefore passes against U, putting it in L. This proves F(K) = K.")
section("Recovering the exact judgment")
text("Induct on D to infer an R type below the requested one. At a sort target the answer is exact. Thus axioms, variables, weakening and products transfer directly. At conversion join the inferred type with the target and reduce to the join. At application the inferred product has reduced components. Join its domain with the inferred argument type. Reduce both to that join and apply. The codomain reduction survives substitution of the unchanged argument.")
text("At abstraction the product premise stays exact in R. Its codomain B has its original R sort under the binder and reduces to the body’s inferred type C. The appendix shows that B handles reductions at its sort. Apply this to B ↠ C. We get a further reduct of C with that same sort. Reduce the body assignment to it, reuse the original rule and abstract.")
text("A sort target is exact. Otherwise ordinary correctness sorts the target. Apply the result just proved to that sorting. This supplies the R premise of the last expansion.")
refs(proof("Representative", "RuleColour", 35), proof("Argument", "RuleColour", 49),
     proof("Mixing", "Pivotal", 121), proof("Theorem", "RuleColour", 76),
     proof("Inference", "Repair", 37), proof("Last step", "Repair", 30))
end()

page(5, "Appendix   /   the typing induction")
title("Why a fixed point suffices")
section("Stability and variables")
text("Call a triple safe if it passes the list test, omitting legality. Handling reductions survives conversion of the type by joining assigned types, and expansion of the subject by joining a requested reduct with the contracted subject. Safety survives conversion of the starting type and further permitted renaming by composition.")
text("Assume F(K) = K. An R-typed variable is safe. It stays a variable after renaming. Every K argument handles reductions by its empty test. A variable-headed application can reduce only in its arguments. At each step expose the chosen product on the function’s returned type by joining. Join its domain with the returned argument type, reduce both to that join and apply. Substitution gives a result below the requested codomain instance. Iterate, then change the ending type by conversion.")
section("Induction under substitution")
text("Substitute into an R proof, mapping variables into an R-valid context to safe terms with their substituted declaration types in D. Induct on the proof to obtain safety of the substituted judgment. Renamings compose with these images. Axioms permit only empty lists. Variables use their images, weakening restricts the substitution and type reduction preserves safety.")
text("For a product subject retain its component inductions and rule. Weakening shifts the components, fixing the bound variable in the codomain. Reducing the assigned type preserves this information since its sort cannot change. A product at a sort permits only empty lists. For any requested reduct, use domain induction to get a further domain X at the same sort in R. Under x:X the variable is safe at the old substituted domain by conversion, which is justified in D by the original sorting. Weaken older images. Use codomain induction there and re-form the product.")
text("At a lambda with empty list choose X in the same way. Body induction gives a further body at a reduct C of the substituted codomain. Use codomain induction on this very reduction. Reduce C to the returned sorted type, re-form the product and abstract. With a first argument, convert it in D to the substituted domain by product inversion. It is safe there since K = F(K). Use it as the variable image in body induction. Follow the tail by codomain conversion and expand the contracted subject back.")
text("For application, ordinary type correctness sorts the function product and its domain. R is sound in D. Ordinary substitution preserves these typings. The argument is safe by induction, and legal, so F(K) = K admits it. Prefix it to the list for the function. The context of an R proof is R-valid by induction. Its variables therefore supply identity images. This gives safety for the original judgment.")
refs(proof("Safety", "Spines", 318), proof("Identity", "Spines", 350),
     proof("Substitution", "Regular", 77), proof("Validity", "Regular", 42),
     proof("Ordinary typing", "Subject", 127))
end()

c.save()
