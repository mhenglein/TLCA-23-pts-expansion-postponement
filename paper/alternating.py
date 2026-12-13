"""Build the alternating-products note with the dependencies in paper/README.md."""
from layout import end, eq, gray, link, page as header, proof, section, setup, text as paragraph, title

c, repo, sources = setup("alternating-products.pdf", "Alternating product rules",
                         "45a9809915e49832e19248f21d802702125ff504")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf"


def page(i, name):
    header(i, name, total=6)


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
text("Fix a set of sorts. Triples range over finite contexts of distinct names and pairs of finite terms up to renaming bound names. Substitution is simultaneous and avoids capture.")
text("An axiom holds in the empty context. A fresh declaration with a sorted type permits its variable and weakening. Given Γ ⊢ A:p and Γ,x:A ⊢ B:q, the rule (p,q,r) forms Γ ⊢ Πx:A.B:r. Abstraction at this product requires both b:B under x:A and a sorting of the product. Application to d:A gives B[d/x].")
section("Testing a term against a class K of triples")
text("A term m at T in Γ handles reductions if")
eq("for every m ↠ v, some w, C satisfy v ↠ w, T ↠ C and Γ ⊢R w:C.")
text("Call (Γ,m,T) legal if Γ ⊢D m:T and Γ ⊢D T:s for some s. Call a triple safe for K if it passes the test below for all choices. F(K) consists of legal safe triples.")
text("Start with a map of variables from Γ into any R-valid Δ preserving every D and R judgment of Γ. In an R-valid context each declaration type has an R sort in its preceding context. Rename m and T by this map. Append any finite list of arguments, including none. At each step choose a D-sorted product Πx:A.B convertible to the current type. Take Δ ⊢D d:A with (Δ,d,A) in K. Apply the current term to d and continue at B[d/x]. The final term must handle reductions at every type convertible to the ending type.")
text("If F(K) = K, every R judgment handles reductions, by Appendices A and B. Page 4 uses this fact on a type occurring in the product premise of abstraction. The subject of the final judgment never changes.")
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
text("Build trees from sorts and products alone, with no variable occurrences. Trees are closed, normal and fixed by substitution. By confluence any convertible term reduces to that tree.")
text("In any specification, if a list starts at a type reducing to a tree, every list over U is already over L. Induct on the tree. The empty list works and a sort permits no argument. At a product tree Πx:D.E the first chosen product Πx:A.B reduces to it. Hence A ↠ D and B ↠ E.")
text("The argument triple at A belongs to U, so it passes against L. To show it belongs to L, test against U after any allowed renaming. The renamed type still reduces to D. By induction on D the requested list is over L. This supplies the answer. The tail of the original list starts at B[d/x], which reduces to E since E is closed. Use induction on E.")
text("It follows that any member of U whose type reduces to a tree belongs to L. Apply the list result after each renaming. No argument was assumed to normalize.")
section("A colour conflict forces a tree")
text("Under the product condition, any two D assignments T,V to m satisfy S(m,T,V). Define S inductively by these three sufficient clauses.")
text("1. T ≡ V.<br/>2. T ≡ p and V ≡ q for sorts p,q. If their colours differ, m reduces to a tree.<br/>3. m ↠ λx:A.b, T ≡ Πx:A.B and V ≡ Πx:A.C, and S(b,B,C).")
text("S survives conversion of T,V, prefixing steps to m and arbitrary substitution, by induction on S. The tree stays fixed. Lift the substitution under x in clause 3. At opposite literal sorts only clause 2 is possible, so m reduces to a tree.")
text("Induct on m, using ordinary generation up to conversion. A variable gives clause 1 by lookup. A sort is a tree. At a product use clause 2. If output colours differ, both pairs of input colours differ since there are only two colours. Induction gives trees for both components, the second in the same extended context. A lambda uses clause 3 on its body.")
text("At g d apply induction to g at products with bodies N,H. Clause 1 gives N ≡ H by joining and projecting, hence N[d/x] ≡ H[d/x]. A sort cannot join a product, excluding clause 2. In clause 3, B ≡ N and C ≡ H by projection. Substitute d in S(b,B,C), convert to N[d/x],H[d/x] and prefix g d ↠ (λx:A.b) d ↠ b[d/x]. Include any final conversions.")
section("Combining the two lemmas")
text("If two convertible subjects have sorts of opposite colours, take a common reduct. Ordinary subject reduction gives both sorts there. The comparison forces a tree, so both subjects reduce to that tree.")
refs(proof("Lists", "TreeGap", 17), proof("Exclusion", "TreeGap", 52),
     proof("Comparison", "ColourConflict", 27), proof("Conflict", "ColourConflict", 109))
end()

page(4, "Completing the proof")
title("Keeping one colour through a list")
text("For a triple in U outside L, choose the colour of any sort of any D-sorted representative convertible to its type. Legality supplies one. If two representatives disagree, join them. Ordinary subject reduction gives the join both colours, hence a tree reduct by page 3. The original type also reduces to that closed normal tree by confluence. This puts the triple in L, a contradiction.")
section("How the colour moves")
text("After renaming, the initial sorting still holds. At each intermediate type T keep one representative X ≡ T with a sort of the starting colour. Join X and the chosen product Πx:A.B at Πx:D.E. Use subject reduction on X ↠ Πx:D.E. It gives the common product the chosen sort of X, regardless of the original sorting of Πx:A.B. Invert formation. D has a sort of the opposite colour, and under x:D the type E has a sort of the starting colour.")
text("The actual argument d:A also has type D by ordinary conversion. Thus E[d/x] has its original sort and represents B[d/x]. Continue with this representative. A has representative D. So any argument in U outside L has opposite colour to the starting triple. Intermediate types need no unique colour.")
section("One fixed point")
text("Take K to be L together with the red triples in U outside L. Members of L pass against K since K ⊆ U. A red triple in K outside L passes against L. Every K list for it uses only L, since no red addition can occur. Thus K ⊆ F(K).")
text("Conversely F(K) ⊆ F(L) = U. Any member outside K would be blue. Every U list for it uses only K, since each argument outside L must be red. It therefore passes against U, putting it in L. This proves F(K) = K.")
section("Recovering the exact judgment")
text("Induct on D to infer an R type below the requested one. At a sort target the answer is exact. Thus axioms, variables, weakening and products transfer directly. At conversion join the inferred type with the target and reduce to the join. At application the inferred product has reduced components. Join its domain with the inferred argument type. Reduce both to that join and apply. The codomain reduction survives substitution of the unchanged argument.")
text("At abstraction the product premise stays exact in R. Its codomain B has its original R sort under the binder and reduces to the body’s inferred type C. Appendix B shows that B handles reductions at its sort. Apply this to B ↠ C. We get a further reduct of C with that same sort. Reduce the body assignment to it, reuse the original rule and abstract.")
text("A sort target is exact. Otherwise ordinary correctness sorts the target. Apply the result just proved to that sorting. This supplies the R premise of the last expansion.")
refs(proof("Representative", "RuleColour", 35), proof("Argument", "RuleColour", 49),
     proof("Mixing", "Pivotal", 121), proof("Theorem", "RuleColour", 76),
     proof("Inference", "Repair", 37), proof("Last step", "Repair", 30))
end()

page(5, "Appendix A   /   substitution")
title("What the induction must preserve")
section("Safety and handling reductions")
text("Fix K = F(K). Write H(Δ,m,T) when m handles reductions at T as on page 2. Write Test(Δ,m,T) when for every K list starting at T in Δ, applying m to that list satisfies H at every type convertible to the ending type. Using the maps on page 2, set")
eq("Safe(Γ,m,T) iff for every ρ : Γ → Δ, Test(Δ,mρ,Tρ).")
text("Maps compose and include the identity on R-valid contexts. Thus safety is preserved by these maps. Test and Safe survive conversion of T. With a first argument the product choices stay the same. With none the ending types agree up to conversion.")
text("H itself survives conversion of T. Join its returned assignment with the new target and reduce the assignment to the join. Also H(Δ,v,T) and m ↠ v imply H(Δ,m,T). Join any requested reduct of m with v and apply H to the path from v. This includes reductions inside annotations.")
text("We use product inversion in two forms. A reduct of Πx:A.B is Πx:X.Y with A ↠ X and B ↠ Y, since a product has no root step. Join any two convertible products. Projecting the two paths to this common product gives convertible domains and convertible codomains.")
section("Why variables are safe")
text("An R-typed variable stays an R-typed variable after a permitted map, so it satisfies H. Each K argument satisfies H by safety and the empty list. A variable-headed term f stays variable-headed. Given f d ↠ w we therefore have w = f′ d′ with f ↠ f′ and d ↠ d′.")
text("Suppose H holds for f at a type convertible to Πx:A.B, and for d at A. Change the first target to this product. H yields f′ ↠ g and d′ ↠ a with R typings g:Πx:X.Y and a:Z, where A ↠ X, A ↠ Z and B ↠ Y. Join X,Z at D. Reduce the two assignments to Πx:D.Y and D, then apply. We have g a:Y[a/x] and B[d/x] ↠ Y[a/x]. This proves H at the next type. Iterate, then use conversion at the end.")
section("The substitution statement")
text("For an R judgment Γ ⊢ m:T prove Test(Δ,mσ,Tσ) for every R-valid Δ and every substitution σ of the following kind. For each declaration x:A in Γ require both Δ ⊢D σ(x):Aσ and Safe(Δ,σ(x),Aσ). Only earlier images occur in Aσ. Such substitutions transport D judgments by ordinary substitution. We use ordinary soundness of R, confluence, generation, type correctness and ordinary subject reduction throughout.")
text("Composing σ with any permitted map out of Δ preserves these two requirements. Thus each induction result also gives Safe(Δ,mσ,Tσ). At a sort only an empty list is possible. Testing there gives a further R-typed reduct at that exact sort, since sorts are normal.")
refs(proof("Tests", "Spines", 25), proof("Variable step", "Spines", 99),
     proof("Variables", "Spines", 126), proof("Substitution", "Regular", 77),
     proof("Transport", "Spines", 203), proof("Ordinary typing", "Subject", 127))
end()

page(6, "Appendix B   /   the typing induction")
title("Changing a binder during the proof")
section("Induct on the R derivation")
text("Axioms hold by weakening in Δ. A variable uses its image. Weakening restricts σ to the old context. In the final R-reduction case, T ↠ V gives Tσ ≡ Vσ, so Test survives by Appendix A. At every product subject Πx:A.B also retain its formation rule (p,q,r), the D sorting A:p and the substitution results for A:p and B:q. Formation supplies these. A later type reduction preserves the data. Weakening transports the sorting and restricts substitutions, keeping x fixed in the second result.")
section("Product formation and the new context")
text("Write A₀ = Aσ. Write B₀ for B under the lifted substitution, which fixes x and weakens all older images. Any requested reduct of the product is Πx:A′.B′, with A₀ ↠ A′ and B₀ ↠ B′. Domain induction gives A′ ↠ X with Δ ⊢R X:p.")
text("In Δ,x:X the variable is safe at X by Appendix A. It is safe at A₀ by conversion. In D it has type A₀ since A₀ ↠ X and ordinary substitution gives A₀:p. The older images weaken by the permitted inclusion into Δ,x:X. This proves both requirements for the lifted substitution. Codomain induction now gives B′ ↠ Y with Δ,x:X ⊢R Y:q. Form Πx:X.Y at r.")
section("Abstraction with and without arguments")
text("For λx:A.b at Πx:A.B use the retained formation data. Write b₀ for the lifted instance. With no arguments, first handle reductions at Πx:A₀.B₀. Any requested reduct is λx:A′.b′ with A₀ ↠ A′ and b₀ ↠ b′. Choose X and the lifted substitution as above. Under x:X the empty test on b₀ gives b′ ↠ w, B₀ ↠ C and an R typing w:C.")
text("Apply codomain induction to this very path B₀ ↠ C. It gives C ↠ Y and Y:q in R under x:X. Reduce w’s assignment to Y, form Πx:X.Y and abstract. Both λx:A′.b′ and Πx:A₀.B₀ reach the required results. Use conversion for any other ending type.")
text("With first argument d:J, the chosen product Πx:J.E is convertible to Πx:A₀.B₀. Product inversion gives J ≡ A₀ and E ≡ B₀. Convert d to A₀ in D and use safety there from membership in K. Extend σ by x mapped to d. Body induction accepts the tail since E[d/x] ≡ B₀[d/x]. The applied lambda contracts to this body with the same tail. Use the expansion property of H from Appendix A.")
section("Application and identity")
text("At application, ordinary type correctness sorts the function product, hence its domain. The substituted argument is legal by ordinary substitution and safe by induction, so it is in K. Prefix it to the list for the function. Finally an R proof has an R-valid context by induction. Its variables give identity images. Taking the empty list proves H for that judgment.")
refs(proof("Lifting", "Spines", 164), proof("Products", "Spines", 225),
     proof("Lambdas", "Spines", 245), proof("Application", "Spines", 269),
     proof("Induction", "Spines", 318), proof("Identity", "Spines", 350))
end()

c.save()
