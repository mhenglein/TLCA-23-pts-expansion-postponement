"""Build the signed-rules note with the dependencies in paper/README.md."""
from layout import end, eq, gray, link, page as header, proof, section, setup, text as paragraph, title

c, repo, sources = setup("signed-rules.pdf", "Closed walks in the product rules",
                         "85304bde9ac5c9ca101ed90ae1bbbbacdf28ba31")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf"


def page(i, name):
    header(i, name, total=7)


def text(s):
    paragraph(s, size=12, leading=15.1, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "The theorem")
title("Closed walks in the product rules")
text("A product rule (p,q,r) forms a dependent product of sort r from a domain of sort p and a codomain of sort q. Start at r and follow either input. Count only domain steps.")
eq("r → p counts one.       r → q counts zero.")
section("Theorem")
text("If every finite walk returning to its start counts an even number of domain steps, expansion postponement holds. Steps follow their arrows. Sorts and edges may repeat. Axioms are arbitrary. Rules may be infinite and multivalued.")
text("For one judgment, it suffices that one finite subtable of axioms and rules deriving it passes this test. Indeed, any proof uses finitely many entries. Restriction cannot introduce an odd return. After proving the result for a finite table we can use all its derivations unchanged in the original system.")
section("The exact last step")
text("Write ↠ for zero or more compatible β contractions, including in annotations, and ≡ for conversion. Ordinary typing D can change B to any convertible A with a sort. Typing R permits only changes B ↠ A without a sort check. Appendix A gives the six shared rules.")
text("For every Γ ⊢D m:A we obtain Γ ⊢R m:A or one final expansion with premises")
eq("Γ ⊢R m:B,     Γ ⊢R A:s,     A ↠ B.")
text("This is Pollack and Poll’s direction. The TLCA sheet sorts B and prints B ↠ A. That step is redundant in R. Appendix A gives a counterexample to the printed replacement.")
section("A cycle that passes")
text("Take three sorts i, a, b. Allow all nine axioms and the four rules")
eq("(a,b,b), (b,a,a), (i,a,a), (i,b,b).")
text("Domain moves between a and b come in pairs on a return. No step leaves i. But two colours cannot make every domain move change colour. Every pair would need opposite colours.")
text("Under X:i, the type Πz:X.i has both sorts a and b by the last two rules and the axioms i:a and i:b. Its domain is a variable. We colour a set of undecided argument tests. The key is to prove that competing sorts cannot give any such test two colours.")
text("The rule (★,★,★) has an odd return. The unrestricted historical problem remains open. OpenAI’s Proposition 22 uses signs on sort profiles under weak normalization. We use individual sorts and assume no normalization.")
refs(proof("Theorem", "SignedRules", 35), proof("Local test", "SignedRules", 21),
     proof("Example", "SignedTest", 53), link("TLCA sheet", sheet),
     link("Poll, p. 91", poll + "#page=3"), link("Pollack, Table 6", sources + "#which-way-does-the-arrow-go"),
     link("OpenAI, Prop. 22", sources + "#closed-walks-in-the-product-table"))
end()

page(2, "The argument test")
title("Which arguments change an answer?")
section("The test F")
text("Fix a finite table passing the test on page 1. Call (Γ,m,T) legal if Γ ⊢D m:T and Γ ⊢D T:s for some s. Say m handles reductions at T in Γ when")
eq("for every m ↠ v, some w, C satisfy v ↠ w, T ↠ C and Γ ⊢R w:C.")
text("Given a class K of triples, F(K) consists of the legal triples passing the following test for every choice. Map the variables of Γ to variables in any R-valid Δ, preserving all D and R judgments. Here each declaration of Δ has an R-sorted type in its preceding context. Rename m and T by this map.")
text("Append any finite list of arguments, including none. At each step choose a D-sorted product Πx:A.B convertible to the current type. Use Δ ⊢D d:A with (Δ,d,A) in K. Apply the current term to d and continue at B[d/x]. The result must handle reductions at each type convertible to the ending type.")
text("A fixed point F(K) = K suffices for the theorem. Appendices B and C prove that every R judgment then handles reductions. Appendix A recovers the exact judgment, including the sorting of A.")
section("Decide as much as possible")
text("F reverses inclusion. Consider pairs L ⊆ U with L ⊆ F(U) and F(L) ⊆ U. Refine by enlarging L and shrinking U. Empty L and full U work. Every chain has an upper bound. Take the union of the lower classes and intersection of the upper ones. Comparability gives inclusion. Each old acceptance still passes against the smaller upper class and each rejection still fails against the larger lower class.")
text("Choose a maximal pair by Zorn’s lemma. The pair F(U), F(L) also qualifies and refines it by reversal of inclusion. Thus L = F(U) and U = F(L). Call triples in U outside L gaps. Assume a gap exists.")
section("The arrows between gaps")
text("Draw x → y if for some L ⊆ M ⊆ U and y in U, x passes in F(M) but leaves it on adding y. Both ends are gaps by the equalities above and y being outside M.")
text("Whenever x passes against K but fails against J for L ⊆ K ⊆ J ⊆ U, there is such an arrow to some y in J outside K. Indeed x is legal. Choose a failed test over J. Add its finitely many argument triples to K one by one. The same test now fails. Take the first addition changing the answer.")
text("Page 3 will show why no nonempty set of gaps closed under these arrows can be coloured with two colours so that every arrow changes colour.")
refs(proof("Lists", "Spines", 18), proof("Tests", "Spines", 34),
     proof("Maximality", "Maximal", 75), proof("Pair", "Interval", 42),
     proof("Arrows", "Interval", 79), proof("First change", "Interval", 103))
end()

page(3, "From arguments to product rules")
title("Following one sort through a list")
section("A closed set of gaps cannot be coloured")
text("For such a nonempty set, add its reds to L to get K. Remove its blues from U to get J. Then L ⊆ K ⊆ J ⊆ U.")
text("We have K ⊆ F(J). Members of L pass against U. A red gap passes against L. Failure against J would give an arrow to a blue gap in J, impossible. Also F(K) ⊆ J. Anyone passing against K belongs to U. A blue gap passes against K only if there is an arrow to a red gap outside K, since it fails against U. This too is impossible. Hence K,J strictly refines our maximal pair.")
section("Where to start in the rule table")
text("A representative of a type T in Γ at sort p is any X ≡ T with Γ ⊢D X:p. Mark every sort of every representative of every gap type. Some sort is marked by legality. Choose a marked s from which every reachable marked sort can return to s. Indeed move to a reachable marked sort that cannot return whenever possible. No previous start can recur. Each move ends among the finitely many rule inputs.")
text("If s reaches p with both parities, no mark is reachable from p. Otherwise extend both walks to that mark and back to s. One return would be odd.")
section("The missing argument")
text("Given a representative X at r, join X and the chosen product Πx:A.B at Πx:D.E by confluence. Ordinary subject reduction gives this last product sort r. Invert formation for a rule (p,q,r) with D:p and E:q under x:D. Since A ↠ D, the argument d:A has type D by ordinary conversion. So E[d/x]:q. Thus D represents A at p and E[d/x] represents B[d/x] at q.")
text("Suppose a list derived with a larger class has no derivation with a smaller class at the same ending type. Take the first triple outside the smaller class. There is one, or the derivation works unchanged. Until then take only r → q. Use E[d/x]:q with the actual d to repeat the join at the next product, now with result sort q. The separate edge r → p leads to D. Take it only at the missing triple. If the second triple is missing we get")
eq("(p,q,r) and (p′,q′,q)       walk r → q → p′.")
text("For x → y a failing list over M with y added has no derivation over M at that end type. Thus y is missing. Renaming preserves the starting representative. From its sort we reach one for y with one domain step.")
section("Lists after substitution")
text("Call T in Γ clear if after every D-typed substitution into any D-valid Δ, every U list at the substituted type is an L list at the same ending type. This persists under typed substitution by composition, and under conversion by reusing the same first product or the ending conversion for an empty list.")
refs(proof("Refinement", "Directed", 41), proof("Start", "RuleRoute", 67),
     proof("Return", "RuleRoute", 77), proof("Product", "Barrier", 13),
     proof("List", "Barrier", 26), proof("Arrow", "Barrier", 38), proof("Clarity", "Barrier", 59))
end()

page(4, "Excluding conflicting parities")
title("Why the chosen colour is unique")
section("How to recognize a clear type")
text("Sorts are clear since they admit only empty lists. A type with a D sort from which no mark is reachable is clear. Its sorting persists after substitution. A missing list would give a reachable mark by page 3. No gap type is clear. Each gap passes against L and clarity would let it pass against U, since permitted renamings are typed substitutions by variable lookup.")
text("If A has a D sort and A,B are clear in Γ and Γ,x:A respectively, Πx:A.B is clear. Given σ and first product Πx:J.H, inversion gives J ≡ Aσ and H convertible to the lifted instance of B. The U argument d:J lies in L as J is clear. Convert d to Aσ in D. Extend σ by d and use clarity of B at H[d/x] for the tail. Empty lists work directly.")
section("Two D assignments T,V to one subject m")
text("Use the inductive comparison with these three clauses, relative to s on page 3.")
text("1. T ≡ V.<br/>2. T ≡ p and V ≡ q for sorts p,q. If s reaches them with opposite parities, m is clear.<br/>3. m ↠ λx:A.b, T ≡ Πx:A.E and V ≡ Πx:A.H. A has a D sort and the comparison holds for b at E,H under x:A.")
text("Conversion of T,V and prefixing steps to m preserve this comparison. So does typed substitution by induction, using stability of clarity in 2 and lifting under the sorted binder in 3. Suppose T,V are sorts reached with opposite parities and m has both types in D. In 1 the sorts coincide by normality, so no mark is reachable from that sort. This makes m clear by its sorting. In 2 normality identifies p,q with T,V, giving clarity directly. In 3 a sort would convert to a product.")
text("Prove the comparison by induction on m, using generation up to conversion. Variables use 1 by lookup. Sorts use 2. Products use 2 since taking both domain steps or both codomain steps preserves the parity difference. Thus both components are clear by induction, the latter in the same extended context. Lambdas use 3 on their bodies.")
text("At g d compare the products assigned to g. In 1 project the codomain conversion and instantiate it. Clause 2 is impossible. In 3 projection and the stored sorting let us convert d to A in D. Substitute d in the comparison for b and both codomain conversions. Prefix g d ↠ (λx:A.b) d ↠ b[d/x]. Include final conversions.")
section("Conclusion")
text("Colour gaps with reachable representatives by walk parity. Opposite parities would give a common reduct with both sorts by D subject reduction. It would be clear, so the gap type would be clear too. This set includes a gap at s, is closed and changes colour on every arrow by page 3, a contradiction. Thus L = U is a fixed point.")
refs(proof("Product", "Barrier", 130),
     proof("Comparison", "ConflictList", 65), proof("Conflict", "ConflictList", 103),
     proof("Conclusion", "LocalSign", 26), link("Sources", sources + "#closed-walks-in-the-product-table"))
end()

page(5, "Appendix A   /   the final inference")
title("Recovering the exact judgment")
section("Common rules")
text("Take any set of sorts, axiom pairs and product triples. Use finite terms up to renaming bound names and finite contexts of distinct variables. Substitution is simultaneous and avoids capture. Use D throughout or R throughout, with the respective change of assigned type on page 1.")
text("An axiom holds in the empty context. Given Γ ⊢ A:p, a fresh declaration x:A permits x:A and weakening of judgments from Γ. Given also Γ,x:A ⊢ B:q, a rule (p,q,r) gives Γ ⊢ Πx:A.B:r. For λx:A.b at that product require both b:B under x:A and a sorting of the product in Γ. Applying g:Πx:A.B to d:A gives g d:B[d/x].")
section("From a fixed point to the final expansion")
text("By Appendices B and C every R judgment handles reductions. Induct on a D derivation to infer an R type to which the requested type reduces. When the request is a sort the answer is exact. Thus axioms, variables, weakening and products transfer directly. At conversion join the inferred type with the target by confluence and reduce the assignment to the join.")
text("At application the inferred product has reduced components. Join its domain with the inferred argument type. Reduce both assignments to match and apply. The codomain reduction survives substitution of the unchanged argument.")
text("At abstraction the product premise stays exact in R. Invert formation. The codomain B has its original R sort q under the binder and reduces to the body’s inferred type C. Since B handles reductions, this path B ↠ C extends to C ↠ Y with Y:q in R. Reduce the body’s assignment to Y, form the product by the original rule and abstract.")
text("A sort target is exact. Otherwise ordinary correctness of types sorts the target. Apply the result just proved to that sorting. This supplies the R premise of the final expansion.")
section("Two limits")
text("Take sorts o,i with only o:o and (o,o,i). In context x:o, put A = (λz:o.z) o. The product Πz:o.o has sort i, so A:o and A ↠ o. Conversion gives x:A. The only R type of x is o by lookup and irreducibility. The printed step adds nothing. One historical expansion does give x:A.")
text("The walk condition has no converse. For simple types use only o:i and (o,o,o). The loop is odd. No lambda has a sort. An application of sort p would require an axiom p:q and a rule with second input q, by inverting the function type and reducing the instantiated codomain to p. No such pair exists. Thus every sorted term is normal by induction on its structure. In particular, the path B ↠ C above is trivial, so EP holds. In context X:o, y:X the odd rule still types an actual call (λz:X.z) y:X.")
refs(proof("Rules", "Rules", 69), proof("Inference", "Repair", 37),
     proof("Last step", "Repair", 30), proof("Printed", "Functions", 209),
     proof("Application", "SortPaths", 116), proof("Converse", "SignedTest", 99))
end()

page(6, "Appendix B   /   substitution")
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
text("Composing σ with any permitted map out of Δ preserves these two requirements. Thus each induction result also gives Safe(Δ,mσ,Tσ). At a sort only the empty list is possible. Test it with that sort itself as ending type. Each requested reduct then reduces further to a term with that exact R sort, since sorts are normal.")
refs(proof("Tests", "Spines", 25), proof("Variable step", "Spines", 99),
     proof("Variables", "Spines", 126), proof("Substitution", "Regular", 77),
     proof("Transport", "Spines", 203), proof("Ordinary typing", "Subject", 127))
end()

page(7, "Appendix C   /   the typing induction")
title("Changing a binder during the proof")
section("Induct on the R derivation")
text("Axioms hold by weakening in Δ. A variable uses its image. Weakening restricts σ to the old context. In the final R-reduction case, T ↠ V gives Tσ ≡ Vσ, so Test survives by Appendix B. At every product subject Πx:A.B also retain its formation rule (p,q,r), the D sorting A:p and the substitution results for A:p and B:q. Formation supplies these. A later type reduction preserves the data. Weakening transports the sorting and restricts substitutions, keeping x fixed in the second result.")
section("Product formation and the new context")
text("Write A₀ = Aσ. Write B₀ for B under the lifted substitution, which fixes x and weakens all older images. Any requested reduct of the product is Πx:A′.B′, with A₀ ↠ A′ and B₀ ↠ B′. Domain induction gives A′ ↠ X with Δ ⊢R X:p.")
text("In Δ,x:X the variable is safe at X by Appendix B. It is safe at A₀ by conversion. In D it has type A₀ since A₀ ↠ X and ordinary substitution gives A₀:p. The older images weaken by the permitted inclusion into Δ,x:X. This proves both requirements for the lifted substitution. Codomain induction now gives B′ ↠ Y with Δ,x:X ⊢R Y:q. Form Πx:X.Y at r.")
section("Abstraction with and without arguments")
text("For λx:A.b at Πx:A.B use the retained formation data. Write b₀ for the lifted instance. With no arguments, first handle reductions at Πx:A₀.B₀. Any requested reduct is λx:A′.b′ with A₀ ↠ A′ and b₀ ↠ b′. Choose X and the lifted substitution as above. Under x:X the empty test on b₀ gives b′ ↠ w, B₀ ↠ C and an R typing w:C.")
text("Apply codomain induction to this very path B₀ ↠ C. It gives C ↠ Y and Y:q in R under x:X. Reduce w’s assignment to Y, form Πx:X.Y and abstract. Both λx:A′.b′ and Πx:A₀.B₀ reach the required results. Use conversion for any other ending type.")
text("With first argument d:J, the chosen product Πx:J.E is convertible to Πx:A₀.B₀. Product inversion gives J ≡ A₀ and E ≡ B₀. Convert d to A₀ in D and use safety there from membership in K. Extend σ by x mapped to d. Body induction accepts the tail since E[d/x] ≡ B₀[d/x]. The applied lambda contracts to this body with the same tail. Use the expansion property of H from Appendix B.")
section("Application and identity")
text("At application, ordinary type correctness sorts the function product, hence its domain. The substituted argument is legal by ordinary substitution and safe by induction, so it is in K. Prefix it to the list for the function. An R proof has an R-valid context by induction. Start and weakening type each declared variable at its own type in R, hence in D. Appendix B gives safety. Thus the identity qualifies. Its empty list proves H for the original judgment.")
refs(proof("Lifting", "Spines", 164), proof("Products", "Spines", 225),
     proof("Lambdas", "Spines", 245), proof("Application", "Spines", 269),
     proof("Induction", "Spines", 318), proof("Identity", "Spines", 350))
end()

c.save()
