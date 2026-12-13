"""A test using one application of two variables. Run with the fonts in layout.py."""
from layout import end, eq, gray, link, page as header, proof, section, setup, text as paragraph, title

c, repo, sources = setup("two-variables.pdf", "One application of two variables",
                         "af1236fb74d423248c18b26c4fcb44b7b1288f3d")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf"


def page(i, name):
    header(i, name, total=6)


def text(s):
    paragraph(s, size=12, leading=15.1, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "The theorem")
title("One application of two variables")
text("Suppose f x can be typed by reducing types only. Can we choose some type for this call and show, still by reductions only, that the chosen type has a sort? If the declarations of f and x are independent, this one question already captures expansion postponement across all pure type systems.")
section("An example with two answers")
text("Use sorts 0, 1, 2, 3, axioms 0:0, 0:1, 1:2 and product rules (0,0,3) and (2,1,3). Let Y = (λz:0.0) 0. Then Y : 0 and Y ↠ 0. Declare x:0 and f:Πy:0.Y. The product has sort 3, which itself has no axiom. Application gives f x : Y. Reducing the assigned type also gives f x : 0. Either answer has a sort. We never have to type 3.")
text("The choice matters inside a larger term. Add b:Y and try λa:1.b. The domain 1 has sort 2. The product rule then requires the body type to have sort 1. The derivation Y:0 does not supply this. Reduce the type of b from Y to 0 and use 0:1. The product Πa:1.0 has sort 3, exactly what the abstraction rule needs.")
section("The exact test")
text("Write D for ordinary typing and R for typing with only reduction of assigned types. Write Γ R m : T for a judgment. Suppose W and U each have an R sort in Γ. Extend by fresh x:U and f:W to form Δ. In particular W cannot depend on x.")
eq("If Δ R f x : T, then for some C and s, Δ R f x : C and Δ R C : s.")
text("Quantify over all such data in specification P. Impose no relation between T and C. There is no ordinary typing among the premises.")
section("Theorem for all specifications")
eq("(∀P EP(P)) ↔ (∀P Test(P))")
text("EP denotes historical expansion postponement. For fixed P, EP implies Test(P). Conversely, assume Test(P) and also Test(P extended by • for q) for each sort q of P, as defined on page 4. Then EP(P) holds. Test(P) alone suffices if P is functional or admits products for every input pair.")
text("The proof replaces a function and its argument by independent variables. All answers for that call agree up to conversion, even with several sorts. A fresh sort lets us force a particular choice of sort when rebuilding an abstraction.")
text("This equivalence leaves the universal test open. Poll’s Problem 6 asks for correctness of the actual type of every R judgment, allowing bare sorts. He states equivalence with EP in functional systems. Our test asks for some result of one form of call.")
refs(proof("Test", "Pair", 11), proof("Theorem", "PairTest", 18),
     proof("Example", "PairTest", 38), link("Poll, Problem 6", poll + "#page=5"))
end()

page(2, "Rules and application")
title("Why any answer works")
section("Rules and direction")
text("Take arbitrary sorts, axioms s:t and rules (s,t,u). Both judgments use the same six rules. Start with an axiom in the empty context. A term A of sort s allows extension by x:A, typing x at A and weakening earlier judgments. From A:s and B:t under x:A form Πx:A.B at u by a rule (s,t,u). Given b:B under x:A and this sorted product, abstract at that product. Apply a term of this product type to a:A to get B[a/x].")
text("Write ↠ for zero or more β contractions anywhere and ≡ for conversion. Use capture-free substitution. D may change B to A if B ≡ A and A has a D sort. R may change B to A if B ↠ A, with no sort check. For each Γ D m : A, EP requires Γ R m : A or")
eq("Γ R m : B     Γ R A : s     A ↠ B.")
text("Only this last step may expand. We follow Poll’s rule. The printed TLCA sheet instead sorts B and has B ↠ A. That step is redundant. In the example on page 1, ordinary conversion gives x:Y but x declared at 0 can only have type 0 by reduction. This is why the direction matters.")
text("We use confluence and product inversion. Convertible terms have a common reduct. A product reduces only to another product by reducing its two parts, so two convertible products have convertible domains and convertible codomains under a common binder.")
section("Necessity")
text("Use the standard ordinary results of type correctness and subject reduction, and β confluence. R implies D by induction. At reduction the old type is a rigid sort or it has a sort, which its reduct retains. Invert any R typing of an application. Before trailing reductions its type is B[a/y], with function type Πy:A.B and argument type A. Weakening shifts both premises. The product has a D sort by type correctness. Invert formation and substitute a. Ordinary subject reduction sorts the final T in D. EP gives the R sorting since a sort cannot reduce. Take C = T.")
section("Sufficiency starts with a more general call")
text("Assume Test(P). In Γ suppose g:W, W:p, a:U and U:q in R, with W ≡ Πy:A.B and U ≡ A. Join W with the product. Its reduct is a product. Join its domain with U and reduce just that domain further. Now f x is typable in Δ. Any two assigned types are convertible. Indeed the product types of f reduce from W, so their codomains have a common reduct. Substitute x and include any trailing reductions.")
text("Apply the test. Weaken g under x:U. Substitute it for f, then substitute a for x in both answer proofs. These substitutions are legal because W and U were formed in Γ. This gives g a : C and C : s in R with C ≡ B[a/y]. Page 5 proves the substitution, generation and agreement facts used here.")
refs(link("TLCA sheet", sheet), link("Poll, Theorem 2 and Problem 5", poll + "#page=4"),
     proof("Necessity", "Pair", 89), proof("Application", "Pair", 136))
end()

page(3, "Reconstruction")
title("The sort needed at a lambda")
section("A second type for the same term")
text("Still assume Test(P). By induction on Γ R m : T there is a second assignment Γ R m : U with T ≡ U and either U a sort or Γ R U : p. At an axiom or product keep the assigned sort, at a variable use its declaration and at a lambda use its introduction product. Weakening shifts the witnesses and a last type reduction preserves compatibility.")
text("Whenever T is convertible to an ordinarily sorted V, the bare-sort case also gives a sorting. Indeed if U is a sort, V ≡ U implies V ↠ U by confluence. Ordinary subject reduction and generation at U give an axiom, available in R by weakening.")
text("This settles the remaining induction case. At application the function’s product and hence its domain have ordinary sorts. Apply the two induction hypotheses and the preceding observation. The application argument on page 2 gives a sorted assignment for the call, convertible to the old result.")
section("From ordinary typing to reduction alone")
text("For Γ D m : T we seek Γ R m : C with T ↠ C. Induct on the ordinary proof. Keep axioms. A requested sort cannot reduce, so extension, weakening and product formation carry over, shifting the path at weakening. At conversion join the inferred type to the target and reduce to that join. At application the inferred product has a reduced domain and codomain. Join the domain with the inferred argument type. Reduce both types to match. Apply to the unchanged argument. Substitution preserves the codomain path.")
text("At λx:A.b write V for the original codomain and C for the inferred type of b. The first line follows by induction, the second by product inversion.")
eq("Γ,x:A R b : C     V ↠ C     Γ R Πx:A.V : t<br/>Γ R A : s     Γ,x:A R V : q     (s,q,t) a rule")
text("In Γ,x:A take a second typing b:U with U:p as above, since U ≡ C ≡ V. It suffices to find U ↠ E with E:r in R and a rule (s,r,u). Reduce to E, form the product and abstract. Finally join E with V and reduce the assigned product’s codomain to that join.")
text("If every input pair is admitted, take E = U. The same choice works for functional systems, where each axiom input and each rule input pair has at most one output. Ordinary uniqueness of types at a common reduct of U and V implies p = q. Page 4 handles all other systems.")
text("After page 4 the induction gives a uniform lemma for every D proof. Now take any Γ D m : T. If T is a sort, C = T. Otherwise apply that lemma separately to Γ D T : s from ordinary correctness. Thus Γ R T : s. No size comparison is needed (page 6).")
refs(proof("Second type", "Companion", 28), proof("Induction", "Repair", 37),
     proof("Functional", "Companion", 68), proof("All pairs", "Companion", 74))
end()

page(4, "Arbitrary specifications")
title("Forcing a sort with one new symbol")
text("Write Γ for the current context, including the binder. We have b:U, U:p and V:q in R and V ≡ U. We want a reduct E of U with E:q in R. Adjoin a fresh sort • with •:• and exactly three extra rules.")
eq("(•,•,•)     (•,q,•)     (q,•,•)")
section("A call whose result remembers its argument")
text("Use → for a nondependent product. Work in the extended system, where we assume the two-variable test too. Use fresh binders.")
eq("H    (• → V) → •<br/>Ξ    Γ,h:H,w:U<br/>g    λy:V. λr:h (λz:•.y).•")
text("We have H:• and H has the inhabitant λj:(• → V).•. In Ξ,y:V the term λz:•.y has type • → V using the second rule, so h (λz:•.y) has type •. By the first and third rules g has the following type, itself of sort •.")
eq("Πy:V. Πr:h (λz:•.y).•")
text("Since V ≡ U, the argument on page 2 gives Ξ R g w : C and Ξ R C : s. It uses two further independent variables and then substitutes g and w. It never needs w:V.")
section("Reading the answer")
text("Invert the application and both lambda typings. Before any reductions the inner lambda is introduced at Πr:h (λz:•.y).F for some F. This product reduces to the codomain used at the outer introduction. Further product reductions can change both domain and codomain. Substitute w for y and include trailing reductions. Thus C is a reduct of")
eq("Πr:h (λz:•.w).F[w/y].")
text("The domain has no redex. Sorting C therefore types h (λz:•.w), hence λz:•.w. Its introduction gives w:E under z:• and sorts Πz:•.E. Variable typing gives U ↠ E. Only • sorts •. The two rules starting with • force E to have sort • or q.")
text("Substitute • for z, b for w and the constant above for h. U is unchanged. The reduct E after substitution contains no •. In an old context, an R proof on an old subject uses only old sorts. Induct on typing. Axioms on old inputs are old. For products both input sorts are old, for lambdas read the body first to get an old codomain. Shifts preserve and reflect old syntax. Substitution and reduction preserve it. Thus E has sort q in P. Page 6 details the inversion, reflection and return to EP.")
refs(proof("Forcing", "GuardTest", 90), proof("Inversion", "GuardTest", 67),
     proof("Reflection", "Guard", 125), proof("Transfer", "GuardTest", 111),
     link("Sources", sources))
end()

page(5, "Appendix A   /   proofs for R")
title("Substitution and generation")
section("Simultaneous substitution")
text("In a valid context each declaration has an R sorting in the preceding prefix. Let σ assign each variable of Γ a term in a valid Δ, typed in R at its declared type after σ. Lift σ through a binder by keeping the fresh variable fixed and weakening all other images. Then Γ R m : T implies Δ R m[σ] : T[σ].")
text("First, substitution preserves reduction. Induct on the reduction. Reflexivity, composition and congruence follow directly, lifting under binders. A root contraction works because (b[a/x])[σ] equals b[σ lifted][a[σ]/x]. Prove this equality by induction on b. Both substitutions send x to a[σ] and older variables to their σ images. Sorts are fixed, application acts componentwise and both sides lift under fresh binders.")
text("First isolate two facts. A typed product gives a sorted domain by induction tracing its formation back through trailing reductions and weakening. Only the domain must be shifted, using ordinary weakening. Given σ as above and a sorting of A[σ] in Δ, its lift is typed into Δ,x:A[σ]. Use start for x and ordinary weakening for each older image. Neither fact requires substitution on typing derivations.")
text("Induct now on typing. An axiom is available in Δ by weakening. At a variable use its image. At weakening restrict the substitution to the earlier declarations. At formation the domain induction licenses the lifted substitution, so apply the codomain induction and form the product. At abstraction use induction on the product premise first. Its sorted domain licenses the lift for the body. Apply abstraction. At application use the substitution identity above. At a type reduction use stability as proved above.")
section("Reading back the rules")
text("A variable has a reduct of its declaration. A product at a sort has formation premises at exactly that output sort. A typing of λx:A.b at T supplies b:E under x:A and a sorted Πx:A.E reducing to T. A typing of g a at T supplies g:Πx:A.B and a:A with B[a/x] ↠ T.")
text("Induct on the R proof in each case. The matching rule gives the witnesses with a reflexive path. Other subject constructors are impossible. A trailing reduction extends the path, fixing any sort. At weakening, shift the preceding witnesses, also under the binder for a codomain or body. This last operation now follows from substitution by the lifted variable inclusion. In the larger context the old variables have their original types by weakening. The binder maps to itself by start.")
section("Agreement for f x")
text("Two assignments at T₁ and T₂ give W ↠ Πy:A₁.B₁ and W ↠ Πy:A₂.B₂, with B₁[x/y] ↠ T₁ and B₂[x/y] ↠ T₂. Join the products. Their common codomain reduces from B₁ and B₂. Substitution of x preserves both paths, so T₁ ≡ T₂. This uses a common declaration for f, even if one subject can have unrelated types in the system.")
refs(proof("Reduction", "Beta", 80), proof("Substitution", "Regular", 77),
     proof("Under a binder", "Regular", 99), proof("Lambda", "Repair", 64),
     proof("Agreement", "Pair", 96))
end()

page(6, "Appendix B   /   proofs for the extension")
title("Inversion and the final judgment")
section("Recovering a sorted reduct")
text("Keep the names from page 4. Write J(y) = h (λz:•.y). If g w : C, application generation gives g : Πy:L.M and M[w/y] ↠ C. Lambda generation gives an outer introduction at Πy:V.N reducing to Πy:L.M. Thus N ↠ M. Its body λr:J(y).• has type N. Generate again. For some F we have Πr:J(y).F ↠ N. Hence")
eq("Πr:J(w).F[w/y] ↠ N[w/y] ↠ M[w/y] ↠ C.")
text("The variable h cannot contract and the argument λz:•.w is normal. Thus product inversion on C gives the R sorting of J(w) with no change to the context or the domain. Application generation gives an R assignment to λz:•.w. Its introduction really uses the binder •, even if a different product was used at application. The body w has type E under z:• and Πz:•.E has a sort. Variable generation gives U ↠ E. Formation and the unique axiom for • leave just the two possible sorts on page 4.")
section("Reflection")
text("Call syntax old when • is absent. The added axioms and rules preserve every original derivation by inclusion. Conversely assume an old context and old subject in R. We prove together that the assigned type is old and the judgment holds after removing the inclusion of sort names. Induct on the extended R proof.")
text("At an axiom the input is old, forcing an old axiom. At a variable the declaration is old and its sorting follows by induction. At weakening shifts do not affect sort names, so apply induction to both premises. In formation the two inductions give old input sorts. Every new rule requires a fresh input. At abstraction the old body in an old extension gives an old codomain. This makes the whole product old, so the other induction applies. Application uses substitution of old syntax. Reduction cannot introduce •, by induction on the path using the same substitution fact. Substitute • for z using •:•. Weaken b under h and substitute it for w, then substitute λj:(• → V).• for h. The path from U persists by substitution. Its start is unchanged since U mentions none of these names. Its endpoint is therefore old and can only have the second of the two candidate sorts, q.")
section("Two separate applications of one proved lemma")
text("The induction on page 3 proves L for all Γ, m and T, where L sends any D judgment to an R proof at some reduct of its type. L never invokes EP. Once L is proved, take a new input and use L on it. If its type T has a D sort, use L a second time with subject T. There is no recursive call within L. The second use gives the exact R sort premise for the single permitted final expansion.")
refs(proof("Sort choice", "GuardTest", 39), proof("Old reducts", "Guard", 174),
     proof("Local sufficiency", "PairTest", 10), proof("Last step", "Repair", 30))
end()
c.save()
