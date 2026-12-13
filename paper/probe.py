"""Build the four-page cofinality note at the cited proof revision."""
from layout import end, eq, gray, link, page, proof, section, setup, text as paragraph, title

c, repo, sources = setup("one-open-call.pdf", "One open call tests cofinality",
                         "619d73a703d2b456806d2629ef039868d0183cb1")
sheet = "https://tlca.di.unito.it/opltlca/problem23.pdf"
poll = "https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=2"


def text(s):
    paragraph(s, size=12, leading=15.5, gap=8)


def refs(*items):
    paragraph("   /   ".join(items), "UI", 10, 14, gray)


page(1, "The result")
title("One open call tests cofinality")
text("Suppose we want to follow β reduction using only selected paths. How much freedom do we lose by requiring one simple call to work? Under the closure laws below, this one call already lets us follow every β reduction, possibly by going further. The proof gives two different annotations to the same function. A common reduct must erase at least one of them.")
eq("W = (λw:v. f w) z       V = f z")
text("Here v, f and z are distinct free variables. A path m J n means that we allow a move from m to n. We first work on raw terms, without typing assumptions. On page 3, W is the type of a call and V is the only type its result can have.")
section("Theorem 1   /   A single test")
text("Take any set of sorts, even the empty set. Terms are variables, sorts, applications, annotated abstractions λx:A.b and products Πx:A.B, up to renaming of bound variables. Write ↠ for zero or more β contractions anywhere, including in annotations. Substitution avoids capture.")
text("Let J be a reflexive, transitive subrelation of ↠, compatible with application and both components of each binder. Require closure under arbitrary simultaneous substitution. Thus m J n gives m[σ] J n[σ]. We require the first property below and test for the second.")
eq("Projection       m J n and m ↠ p imply some t with p J t and n ↠ t.<br/>Cofinality       m ↠ n implies some t with m J t and n ↠ t.")
text("Then J is cofinal if and only if W J V. Projection starts with a selected path and moves it across an unrestricted one. Cofinality starts with only the unrestricted path. The selected path must start at the original term.")
section("What this tells us about TLCA 23")
text("A proof of expansion postponement may try to change the assigned type of a term only along selected paths when the term contracts. Requiring the result on page 3 to have a type reached this way forces cofinality. This conclusion concerns how far J can reach. It says nothing yet about the typing of the endpoints.")
text("There is a second issue. To type a lambda, the type assigned to its body must also work in the product that licenses the lambda. Changing the body type along J may require forming a new product. Page 4 gives the exact additional product condition for an equivalent formulation of the historical problem. Its general validity remains open here.")
refs(proof("Lean definitions", "Probe", 9), proof("Theorem 1", "Probe", 128),
     proof("Negative control", "Probe", 180), link("Original sheet", sheet))
end()

page(2, "Proof of Theorem 1")
title("Two annotations force a contraction")
text("Since W ↠ V and V is in normal form, cofinality implies W J V. Conversely assume W J V. Consider an arbitrary redex r and its contractum u.")
eq("r = (λx:A.b) a       u = b[a/x]")
section("1   /   Change the inner annotation")
text("Pick any term M. Substitute A for v, λx:M.b for f, and a for z in the given path. Take w fresh for all the terms. Substitution closure gives")
eq("(λw:A. (λx:M.b) w) a J (λx:M.b) a")
text("Contract the inner call on the left under w. The new function λw:A.b[w/x] is λx:A.b up to a bound name. The entire left term therefore reduces to r. Project the displayed J path across that reduction. We obtain a term p with")
eq("r J p       (λx:M.b) a ↠ p.")
section("2   /   Use two different variables for M")
text("Use distinct variables i and j as annotations. Write p and q for the two outputs. Since r J p implies r ↠ p, we may project r J q across r ↠ p. This gives p J t and q ↠ t. By transitivity and inclusion in ↠,")
eq("r J t       (λx:i.b) a ↠ t       (λx:j.b) a ↠ t.")
text("If neither path on the right contracted its root, the left side of the application t would be a lambda with both annotations i and j. Neither variable reduces. Thus at least one root contracted. Before that step, b and a could have become b′ and a′. The resulting path continues from b′[a′/x] to t. By compatibility and substitution, u ↠ b′[a′/x] ↠ t.")
section("3   /   Concatenate")
text("Induct on the construction of ↠. The head case is proved above. Reflexivity and compatibility follow from the corresponding laws for J. For m ↠ p ↠ n, the two induction hypotheses give m J y with p ↠ y and p J z with n ↠ z. Project the latter J path across p ↠ y to obtain y J t and z ↠ t. Then m J t and n ↠ t, as required.")
text("The identity relation satisfies the closure laws and projection. It fails the test since W and V are distinct. Theorem 1 does not require equality of J and ↠.")
refs(proof("Substitution", "Probe", 67), proof("Root cases", "Probe", 49),
     proof("Two annotations", "Probe", 90), proof("Concatenation", "Probe", 105))
end()

page(3, "A typed example")
title("Which type can the result have?")
text("Let a pure type specification consist of any sorts, any axiom pairs and any product triples. Write D for ordinary typing and R for reduction-only typing. Both use the following rules. Read each rule throughout with the same relation. Write Δ = Γ,x:A with x fresh.")
eq("Axiom      ⊢ s : t for each axiom (s,t).<br/>Start      Γ ⊢ A : s gives Δ ⊢ x : A.<br/>Weaken      Γ ⊢ m : T and Γ ⊢ A : s give Δ ⊢ m : T.<br/>Product      Γ ⊢ A : s and Δ ⊢ B : t give Γ ⊢ Πx:A.B : u for a triple (s,t,u).<br/>Abstract      Δ ⊢ b : B and Γ ⊢ Πx:A.B : s give Γ ⊢ λx:A.b : Πx:A.B.<br/>Apply      Γ ⊢ f : Πx:A.B and Γ ⊢ a : A give Γ ⊢ f a : B[a/x].")
text("D can change type B to a β-convertible A if Γ ⊢D A : s. R can change B to A if B ↠ A, with no sorting premise. All types in the example below are checked in R.")
section("Theorem 2   /   A single typed call")
text("Take the sole sort ★ with ★ : ★ and the rule (★,★,★). Use a nondependent arrow for an unused binder. Declare the four variables in this order.")
eq("Γ = v:★, f:v → ★, z:v, q:f z")
text("Both W and V have sort ★. In fact f w has type ★ under w:v. The product Πw:v.★ is sorted, so we may abstract and apply to z. Use W to type the identity.")
eq("Γ ⊢R λx:W.x : Πx:W.W<br/>Γ ⊢R λx:W.x : Πx:V.W<br/>Γ ⊢R (λx:W.x) q : W")
text("The second line reduces just the assigned domain, using W ↠ V. The third uses q:V. The contractum is q. For a relation J as on page 1, consider the request")
eq("Find U with W J U and Γ ⊢R q : U.")
text("This request succeeds exactly when J is cofinal. Indeed a variable can receive only a reduct of its declared type. Strip final type reductions and inspect the variable rule. Here V is normal, so U = V. Conversely, W J V suffices. Apply Theorem 1 in both directions.")
text("The example succeeds with J equal to ↠. The two auxiliary variable annotations on page 2 need no typing, because the substitution law on page 1 is unrestricted.")
refs(proof("Typing rules", "Rules", 69), proof("Premises", "Probe", 196),
     proof("Call", "Probe", 215), proof("Theorem 2", "Probe", 231))
end()

page(4, "Expansion postponement")
title("The remaining product premise")
text("Historical expansion postponement (EP) asks that Γ ⊢D m : A imply either Γ ⊢R m : A or one final expansion from Γ ⊢R m : B and Γ ⊢R A : s with A ↠ B. Neither premise may use expansion. This follows Pollack and Poll. The printed TLCA sheet instead sorts B and uses B ↠ A, duplicating reduction. For example, in the system of page 3, x:★ can receive type (λy:★.y) ★ by ordinary conversion. The printed rules can give x only type ★.")
section("Theorem 3   /   A criterion for each specification")
text("EP holds if and only if there exists a J as on page 1 satisfying W J V and the following product condition for every context, domain, codomain and sort.")
eq("Γ ⊢R Πx:A.B : s and B J C imply Γ ⊢R Πx:A.C : t for some sort t.")
text("For necessity take J equal to ↠. Projection follows by confluence. R is sound for D. Indeed at each type reduction the old type is a sort, hence unchanged, or is itself sorted by ordinary type correctness. In the latter case ordinary subject reduction sorts the new type, so conversion applies. Now reduce the product in D and apply EP. Its sort cannot reduce, so the product has the required R proof at the same sort.")
section("Sufficiency")
text("Given J, induct on ordinary derivations to type the same subject in R at some reduct of the requested type. Axioms are unchanged. The hypotheses for variable declarations, weakening declarations and product components end at sorts. These cannot reduce. Thus the rules still apply. At conversion take a common reduct of the inferred and requested types by Church–Rosser and use type reduction.")
text("For application the function type inferred from Πx:A.B is a product Πx:A′.B′ with A ↠ A′ and B ↠ B′. Join A′ with the inferred argument type. Reduce the two assigned types to agree on this domain. The result B′[a/x] is a reduct of B[a/x].")
text("At abstraction the product premise still gives Γ ⊢R Πx:A.B : s. The body may have type E with B ↠ E. Theorem 1 supplies C with B J C and E ↠ C. Form the product at C by the condition, reduce the body type to C, and abstract. The resulting product is a reduct of the requested one.")
text("Finally an ordinary type A is a sort or is itself typed at a sort. In the first case its inferred reduct equals A. In the second, apply the completed induction to A at that sort. This gives the missing R premise for the one allowed expansion. The open step is obtaining the product condition together with the test on J.")
refs(proof("Theorem 3", "Probe", 156), proof("Induction", "Repair", 37),
     proof("Final step", "Repair", 30), link("Poll, p. 1", poll), link("Source notes", sources))
refs(proof("Ordinary type correctness", "Regular", 141), proof("Subject reduction", "Subject", 127), proof("Confluence", "Beta", 231))
end()
c.save()
