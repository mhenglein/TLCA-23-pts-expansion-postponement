"""Rebuild the one-sort note, with proof links pinned to the audited source."""
from layout import end, eq, gray, link, page, proof, section, setup, text as paragraph, title

c, repo, sources = setup("one-sort.pdf", "When one sort suffices",
                         "fbe378bbc9d328662c66a0cd8811dfb86be2a792")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://doi.org/10.1017/S095679689700292X"


def text(s):
    paragraph(s, size=12, leading=15.3, gap=7)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray, gap=6)


page(1, "The question")
title("When one sort suffices")
text("A pure type system specifies sorts, axioms (s,t) and rules (s,t,u). Take just one sort ★, the axiom ★ : ★ and the rule (★,★,★). What would postponement here imply?")
section("Theorem 1   /   Three equivalent statements")
text("1. Historical expansion postponement (EP) holds in the one-sort system above.")
text("2. EP holds in every functional system. Each sort has at most one axiom output. Each pair of sorts has at most one product output.")
text("3. EP holds in every system with at least one product output for each pair of sorts. There is no condition on the axioms in this case.")
text("We replace all sort names by ★, then restore them using two derivations together. An ordinary proof supplies the original sorts. A proof without expansion supplies the shape of the assigned type. The one-sort question and general EP remain open here.")
section("Which expansion?")
text("Terms are variables, sorts, applications, annotated lambdas and products, up to renaming of bound variables. Write ↠ for zero or more β contractions anywhere, including in annotations. Write ≡ for β conversion. Use capture-free substitution. D and R share these rules, each using its own judgment throughout. Put Δ = Γ,x:A for fresh x.")
eq("Axiom      ⊢ s : t in the empty context for an axiom (s,t).<br/>Start      Γ ⊢ A : s gives Δ ⊢ x : A.<br/>Weaken      Γ ⊢ m : T and Γ ⊢ A : s give Δ ⊢ m : T.<br/>Product      Γ ⊢ A : s and Δ ⊢ B : t give Γ ⊢ Πx:A.B : u for a rule (s,t,u).<br/>Abstract      Δ ⊢ b : B and Γ ⊢ Πx:A.B : s give Γ ⊢ λx:A.b : Πx:A.B.<br/>Apply      Γ ⊢ f : Πx:A.B and Γ ⊢ a : A give Γ ⊢ f a : B[a/x].")
text("D permits changing B to T if B ≡ T and Γ ⊢D T : s. R permits changing B to T if B ↠ T, with no sorting premise. EP requires each Γ ⊢D m : T to have an R proof or just one final step from")
eq("Γ ⊢R m : B      Γ ⊢R T : s      T ↠ B.")
text("Both premises must be free of expansion. This is the reading of Pollack and Poll. The TLCA sheet instead sorts B and asks for B ↠ T. That step is already a reduction. So for input using only the printed rules, relabel every printed expansion as a reduction. For ordinary input the printed replacement fails, as shown on page 4.")
text("Links point to Lean. Our earlier paper (linked on page 2) proves the background facts on pp. 5–7 and a sufficient condition used only in the example. EP holds if no product output sort is a product domain sort (pp. 1–4 and 8).")
refs(proof("Functional", "Reflection", 220), proof("All pairs", "Reflection", 226),
     link("Printed sheet", sheet), link("Poll (1998)", poll), link("Sources", sources), link("Lean audit", repo + "formal/audit.json"))
end()

page(2, "Restoring ordinary products")
title("What must survive an abstraction?")
text("Write |m| for m with each sort replaced by ★. Apply this map to every declaration of a context. It retains all binders, applications and annotations. We will prove the following stronger result under either hypothesis on the original system in Theorem 1.")
section("Lemma 2   /   Restoring an assigned type")
eq("Given Γ ⊢D m : T and |Γ| ⊢R |m| : U in their respective systems,<br/>there is V with Γ ⊢R m : V, V ≡ T and |V| = U.")
text("The equality prescribes a whole term. Conversion of the two erased types would be weaker. To build V, we will need the following property of ordinary typing alone.")
section("Product replacement")
eq("If Γ ⊢D Πx:A.B : s, Γ,x:A ⊢D b : E and E ≡ B,<br/>then Γ ⊢D Πx:A.E : u for some u.")
text("We recall the facts used below. By confluence, convertible terms have a common reduct. A product reduces only in its two parts. Thus convertible products have convertible domains and codomains. Sorts cannot reduce, so convertible sorts are equal.")
text("Ordinary generation recovers the premises for the outer constructor of a subject, with the resulting type convertible to the assigned type. Induct on the proof. A conversion extends this path. Weakening shifts each recovered premise, also below a binder. The latter follows by exact substitution of the old variables into the enlarged context. For a variable use its declaration. In R the same argument gives a reduction path instead.")
text("We also use ordinary subject reduction and correctness of types. An assigned type is either a sort or itself sorted. Thus R implies D by induction. For a proper reduction of an assigned type its source is sorted, so ordinary subject reduction sorts its target for conversion.")
text("In a functional system ordinary types of the same term are convertible. Induct on the term and use generation twice. For variables use the same declaration, for sorts the same axiom output. At a product the two inductions identify the component sorts, so the rule outputs agree. At a lambda apply induction to the body under its actual binder. At application compare the two function types, then substitute the same argument in the convertible codomains.")
text("To prove replacement, recover A : p, B : q and (p,q,s). If E is a sort, B ↠ E by confluence, so E : q. Otherwise E has a sort r. In the functional case join B and E. Their common reduct has both sorts q and r, hence q = r. Reuse (p,q,s). In the all-pairs case simply use a rule for (p,r). No axiom for every sort is assumed.")
refs(proof("Generation", "Uniqueness", 21), proof("Uniqueness", "Uniqueness", 70),
     proof("Replacement", "Uniqueness", 108), proof("Functional case", "Uniqueness", 117),
     proof("All pairs", "Uniqueness", 133))
refs(proof("Type correctness", "Regular", 141), proof("Subject reduction", "Subject", 127),
     proof("R implies D", "Subject", 130), link("Earlier paper and proof appendices", repo + "output/pdf/passing-a-lambda.pdf"))
end()

page(3, "Proof of Lemma 2")
title("Recover the domain before the codomain")
text("Call a context R-valid when its declarations are sorted in R in their preceding contexts. Start and weakening then give all declared variables and all axioms. Assume product replacement.")
section("The induction statement")
text("Induct on any one-sort R proof Ξ ⊢R v : w. Allow any R-valid original context Δ and any variable map ρ into Δ. For each declaration x:X of Ξ require a declaration ρ(x):A with |A| = Xρ. Rename free variables only, fixing fresh binders. Prove the following implication.")
eq("If Δ ⊢D m : T and |m| = vρ, then some V satisfies<br/>Δ ⊢R m : V, V ≡ T and |V| = wρ.")
text("Also, if v = Πx:X.Y, retain this same implication for X at ★, with all maps and contexts. In either implication if T is a sort and the one-sort output is ★, then V is a sort convertible to T, hence V = T.")
section("The cases")
text("For an axiom, generation in D gives the original axiom. For start, use the declared type of the image variable. Both are available by validity. For weakening restrict ρ to the earlier declarations, leaving Δ and the D proof unchanged. Restriction also preserves the extra domain assertion.")
text("At a product, recover its two D sortings and rule. Use induction on the domain at its original sort. Extend Δ by this R-sorted domain and ρ by the fresh variable. The new declaration meets the image condition. Restore the codomain at its original sort, then use the same rule. Save the domain induction separately as required.")
text("At a lambda, D gives b : B under x:A and a sorted Πx:A.B convertible to T. The one-sort proof uses body type Y. We may lack |B| = Yρ. First use the saved domain assertion of the product premise to sort A in R. Extend the map as above. Restore the body at E with E ≡ B and |E| = Yρ. Thus b : E also holds in D. Product replacement sorts Πx:A.E in D. Its image now agrees exactly with the renamed product premise. Its induction restores this sorting in R. Abstract at Πx:A.E.")
text("At application f a, D gives f : Πx:A.B and a : A, with B[a/x] ≡ T. If the one-sort function type is Πx:X.Y, induction gives f : Πx:L.E and a : Z in R. The product shape follows from its image. By conversion L ≡ A ≡ Z and E ≡ B. Join L and Z at W. Reduce the assignments to Πx:W.E and W and apply. The domain disappears. The image of E[a/x] is exactly Yρ with |a| substituted.")
text("For a final type reduction, lift the renamed path to the restored type. This works step by step since erasure preserves each constructor and commutes with substitution by structural induction. At a redex the original head must be a lambda. Reduce the R assignment. Retain any domain assertion unchanged.")
refs(proof("Induction", "Reflection", 112), proof("Domain", "Reflection", 57),
     proof("Lambda", "Reflection", 69), proof("Application", "Reflection", 89),
     proof("Path lifting", "Collapse", 94))
end()

page(4, "Conclusion and limit")
title("Where the proof stops")
section("Recovering the context and the last step")
text("Lemma 2 assumes an R proof over |Γ|. No EP is needed here. Prove R-validity of Γ by length induction from any D proof over Γ and any R proof over |Γ|. The empty case is immediate. For Γ = Δ,x:A, at start or weakening read the declaration sorting. Otherwise follow the product premise at a lambda and the first premise elsewhere. This gives Δ ⊢D A : s and |Δ| ⊢R |A| : ★. Induction gives R-validity of Δ. Page 3 on these two sortings with the identity map gives Δ ⊢R A : s. Extend by A. Use the identity again on the two original proofs to finish Lemma 2.")
text("Erasure preserves D and R by induction on typing. The one-sort system has the required axiom and rule, and erasure commutes with substitution and reduction. Assume EP there. Erase Γ ⊢D m : T and discard any final expansion from its one-sort answer. Lemma 2 gives Γ ⊢R m : V with V ≡ T. Join V and T at W and reduce the assignment to W.")
text("We have proved uniformly that some reduct of each ordinary type is attainable in R. If T is a sort then W = T. Otherwise Γ ⊢D T : s. Use the completed result on this judgment to get Γ ⊢R T : s since s cannot reduce. This licenses exactly the final expansion to T.")
text("Conversely, the one-sort system belongs to both classes. Even if the singleton is taken in another universe, relabel ★ by its unique sort, apply EP, then erase the returned proof. This works in any system containing o:o and (o,o,o). Erasing after relabelling restores each original one-sort term. This proves Theorem 1.")
section("A system where Lemma 2 fails")
eq("Axioms      0 : 0, 0 : 1, 1 : 2.       Rules (0,0,3), (2,1,3).")
text("Use natural numbers as sorts and only these axioms and rules. Put Y = (λz:0.0) 0. The first rule gives Y : 0 and Y ↠ 0. In context y:Y, reduce the assigned type of y to 0. The second rule gives Πx:1.0 : 3, so λx:1.y has this product type in R. After erasure we may instead keep |Y| as codomain, since |Y| : ★. Thus λx:★.y has type Πx:★.|Y| in the erased context.")
text("Yet Y : 1 is impossible even in D. Otherwise generation gives the head type Πz:L.B with B[0/z] ≡ 1 and a sorted introduction product Πz:0.E with E ≡ B. Since 0 lacks sort 2, only the first rule can form this product. Hence E : 0 under z:0. Substituting 0 gives E[0/z] : 0. It reduces to 1 by confluence, forcing 1 : 0 by subject reduction, impossible.")
text("Any R introduction for λx:1.y uses a codomain below Y, either Y or 0. The former would require Y : 1 since 1 has only sort 2. The latter stays 0 under reduction. Neither restores |Y|. EP still holds by the result cited on page 1. The sole output 3 is never a domain sort.")
text("The same Y witnesses the printed failure on page 1. In context x:0, D assigns x the type Y by conversion. R can only assign 0, and the printed step adds nothing. A historical final expansion works because Y has sort 0 in R and reduces to 0.")
refs(proof("Context", "Reflection", 185), proof("Transfer", "Collapse", 138), proof("Final step", "Repair", 30),
     proof("Converse", "Collapse", 80), proof("Example", "ManySorts", 131),
     proof("Disjoint sorts", "Functions", 194))
end()
c.save()
