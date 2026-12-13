"""Build the short mathematical note with ReportLab 4.4.9 and macOS fonts."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parents[1]
out = root / "output/pdf/one-codomain.pdf"
out.parent.mkdir(parents=True, exist_ok=True)
fonts = Path("/System/Library/Fonts/Supplemental")
for alias, name in [("Text", "STIXTwoText"), ("Head", "Arial Bold"), ("UI", "Arial"),
                    ("Math", "Arial Unicode")]:
    pdfmetrics.registerFont(TTFont(alias, str(fonts / (name + ".ttf"))))
pdfmetrics.registerFontFamily("Text", normal="Text", bold="Head")
c = Canvas(str(out), pagesize=(595, 842), invariant=1)
c.setTitle("One codomain for two premises | TLCA 23")
c.setAuthor("TLCA 23 research notes")
navy, teal, gray = "#142D41", "#006658", "#45596C"
repo = "https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/be886078acd1c18230ce69ee446dcaf9faec8e37/"
lean = repo + "formal/FrontierResearch/"
sources = repo + "sources/README.md"
def link(label, url):
    return f'<link href="{url}" color="{teal}"><u>{label}</u></link>'
def proof(label, module, line):
    return link(label, lean + module + ".lean#L" + str(line))
def page(num, topic):
    global y
    c.setFillColor(HexColor(teal))
    c.setFont("Head", 9)
    c.drawString(60, 792, "TLCA   /   23       " + topic.upper())
    c.setFont("UI", 9)
    c.drawRightString(535, 792, "Research note     /     13 December 2026")
    c.setStrokeColor(HexColor("#A9C8C4"))
    c.line(60, 780, 535, 780)
    c.line(60, 60, 535, 60)
    c.setFillColor(HexColor(gray))
    c.drawString(60, 40, "Expansion postponement in pure type systems")
    c.drawRightString(535, 40, f"{num}    /    4")
    y = 758
def text(s, font="Text", size=12.3, leading=16, color=navy, gap=9, inset=0):
    global y
    for sym in "∃∀⊢→★≡∧↠↔∈≠⊆":
        s = s.replace(sym, f'<font name="Math">{sym}</font>')
    style = ParagraphStyle("p", fontName=font, fontSize=size, leading=leading,
                           textColor=HexColor(color), splitLongWords=False)
    p = Paragraph(s, style)
    _, h = p.wrap(475-inset, 740)
    y -= h
    p.drawOn(c, 60+inset, y)
    y -= gap
def title(s):
    text(s, "Head", 23, 29, navy, 14)
def section(s):
    text(s, "Head", 13, 17, teal, 6)
def eq(s):
    import re
    global y
    c.setFont("Math", 11.5)
    c.setFillColor(HexColor(teal))
    for row in s.split("<br/>"):
        cols = re.split(" {2,}", row)
        x = [76, 146] if len(cols) == 2 and cols[0].isalpha() else [76, 218, 400]
        y -= 16
        for offset, label in zip(x, cols, strict=False):
            assert offset + pdfmetrics.stringWidth(label, "Math", 11.5) < 535
            c.drawString(offset, y, label)
        y -= 2
    y -= 12
def end():
    print("Last baseline margin", round(y))
    c.showPage()

page(1,"The question")
title("One codomain for two premises")
text("To type a function, we check its body and form its dependent function type. Both checks must use the same result type. Removing expansions can change the first check while leaving the second fixed.")
text("We give an exact local criterion for expansion postponement (EP) and a test that every counterexample must pass. We do not know whether the criterion always holds.")
section("Theorem 1   /   The local criterion")
text("Fix any pure type specification. Write D for ordinary typing, R for typing with reduction alone, and B ↠ C for zero or more β contractions. In the following display Δ is Γ extended by x : A. Suppose we have all five premises.")
eq("Δ ⊢D b : B                 Γ ⊢D Πx:A.B : s<br/>Δ ⊢R b : C                 Γ ⊢R Πx:A.B : s                 B ↠ C")
text("EP for this specification is equivalent to the following requirement for every such instance. There exist a type E and a sort t satisfying")
eq("B ≡β E                       Δ ⊢R b : E                       Γ ⊢R Πx:A.E : t .")
text("The condition does not insist on E = C. We allow any sort t. When E works, confluence lets us reduce the result of abstraction back to a reduct of the requested product. We never have to prove that the common reduct itself forms a product before abstraction.")
section("Why the direction matters")
text("Take one sort ★ with ★ : ★ and the product triple (★, ★, ★). Declare x : ★. Consider the type U = (λy:★.y) ★. Starting from the axiom, the variable and weakening rules give y : ★ and ★ : ★ in y : ★. Form Πy:★.★, abstract y, apply to ★, then weaken to x : ★. This proves U : ★ without conversion.")
text("Since U ↠ ★, one expansion assigns U to x. Both rules in the printed TLCA display instead reduce the old type. Starting at x : ★, neither can move. Indeed the only possible last steps for x in this singleton context are start and type changes. Weakening cannot introduce the newest variable. Thus the literal replacement loses an ordinary judgment.")
text("The example specializes Poll’s observation after Theorem 4. It leaves historical EP open.<br/>" + link("Printed sheet","https://tlca.di.unito.it/opltlca/problem23.pdf") + "   /   " + link("Lean example",repo+"formal/FrontierResearch.lean#L46") + "   /   " + proof("Lean criterion","Repair",131), "UI", 10, 14, gray)
end()

page(2,"Definitions")
title("What may change in a derivation?")
text("A specification consists of a set of sorts S, axioms Ax ⊆ S × S, and rules Ru ⊆ S × S × S. The relations may be multivalued. Terms are variables, sorts, applications, annotated abstractions and dependent products. Terms are taken up to bound names. Substitution avoids capture. Reduction contracts (λx:A.b) a to b[a/x] anywhere, including in annotations. Convertibility ≡β is its equivalence closure.")
section("Six common rules")
text("Write ⊢ throughout a rule for one fixed relation, D or R. A context lists distinct variables in order. Each declaration uses only earlier variables. In the rules below x is fresh, Δ = Γ,x:A, and s,t,u are sorts.")
eq("Axiom        If (s,t) ∈ Ax, the empty context derives s : t.<br/>Start          Γ ⊢ A : s gives Δ ⊢ x : A.<br/>Weaken     Γ ⊢ m : T and Γ ⊢ A : s give Δ ⊢ m : T.<br/>Product     Γ ⊢ A : s and Δ ⊢ B : t give Γ ⊢ Πx:A.B : u if (s,t,u) ∈ Ru.<br/>Abstract    Δ ⊢ b : B and Γ ⊢ Πx:A.B : s give Γ ⊢ λx:A.b : Πx:A.B.<br/>Apply        Γ ⊢ f : Πx:A.B and Γ ⊢ a : A give Γ ⊢ f a : B[a/x].")
section("The type change rules")
text("Ordinary conversion takes Γ ⊢D m : B and Γ ⊢D A : s with B ≡β A to Γ ⊢D m : A. In R the only type change takes Γ ⊢R m : A to Γ ⊢R m : B when A ↠ B. There is no additional premise on B.")
text("EP asks for every Γ ⊢D m : A to have either an R derivation at A, or this single final inference with both premises entirely in R.")
eq("Γ ⊢R m : B                 Γ ⊢R A : s                 A ↠ B<br/>Hence                 Γ ⊢ m : A")
text("The printed rule instead sorts B and requires B ↠ A. The historical rule follows Pollack’s Table 6 and Conjecture 3.1, pp. 279–280, his thesis §4.7, and Poll’s opening display. We keep the ordinary abstraction rule throughout.")
section("Reduction facts")
text("Sorts cannot reduce. Products reduce componentwise. Convertible terms have a common reduct by Church-Rosser. Our Lean proof uses parallel β reduction. Each parallel reduct steps in parallel to the complete development of the source. Iterating this diamond joins finite paths.")
text(proof("Rules and EP","Rules",93)+"   /   "+proof("Common reduct","Beta",231)+"   /   "+link("Primary sources and hypotheses",sources), "UI",10,14,gray)
end()

page(3,"Proof")
title("From local agreement to a final step")
text("Assume the requirement in Theorem 1. First prove a uniform assertion by induction on a finite ordinary derivation.")
eq("Γ ⊢D m : A    implies ∃ C with A ↠ C    and Γ ⊢R m : C .")
section("The induction")
text("Axioms carry over. Every premise ending at a sort keeps that same sort because a sort has no proper reduct. This handles start and both premises of product formation. In weakening, use the unchanged declaration and weaken the first result. Renaming preserves the reduction path.")
text("At conversion, let the old type be B and the requested type A. The first induction hypothesis gives m at a reduct C of B. As C ≡β A, take a common reduct and reduce the type of m to it.")
text("At application, the hypotheses give f at a reduct of Πx:A.B and a at a reduct A₂ of A. Product inversion gives the function type Πx:A₁.B₁ with A ↠ A₁ and B ↠ B₁. Join A₁ and A₂ at U. Reduce the function type to Πx:U.B₁ and the argument type to U. Application gives B₁[a/x]. Substitution carries the path from B to B₁ to a path from B[a/x] to B₁[a/x]. The argument itself never changed.")
text("At abstraction, the two input premises and the induction results give exactly the five premises on page 1. Choose E,t as there. Abstraction now gives λx:A.b at Πx:A.E in R. Join B and E at F and reduce this assigned type to Πx:A.F. It is a reduct of Πx:A.B. This finishes the induction.")
section("Recovering the sort premise")
text("Ordinary correctness of types says that A is a sort or Γ ⊢D A : s for some s. In the first case C = A. In the second, apply the completed uniform assertion to the derivation of A : s. This gives Γ ⊢R A : s exactly. Together with Γ ⊢R m : C and A ↠ C it supplies the historical last step.")
text("For completeness, correctness follows by induction on ordinary typing. Axiom and product return sorts. Start weakens its formation proof. Weakening transports the induction result. Abstraction and conversion supply the sorted type directly. In application the function type is a product, hence sorted by induction. Invert its formation and substitute the argument into the sorted codomain. The structural details follow on page 4.")
text(proof("Induction","Repair",37)+"   /   "+proof("Last step","Repair",30)+"   /   "+proof("Type correctness","Regular",141), "UI",10,14,gray)
end()

page(4,"Converse and limits")
title("Which examples could refute EP?")
section("The converse")
text("Assume EP and the premises on page 1. Abstract in D and remove the possible final expansion from the EP output. This gives an R typing of λx:A.b at some T with Πx:A.B ↠ T. Invert that R typing. For some E and t we obtain")
eq("Πx:A.E ↠ T                Δ ⊢R b : E                Γ ⊢R Πx:A.E : t .")
text("Indeed, induction on the R proof gives these facts directly at introduction. A final reduction composes with the path to T. In weakening, only a lambda can become a lambda by shifting variables. Weaken the product and insert the new declaration before the bound variable in the body proof. No other rule can end the derivation. Invert the two product paths to T. Their codomains reach the same term, so B ≡β E. This proves necessity.")
section("Structural details")
text("In either system one can substitute simultaneously into a valid target context when each source variable is sent to a term of its substituted declared type. Induct on the derivation. Axioms weaken into the target. Start uses the given image, and weakening restricts the map to the preceding context. Product and abstraction lift the map by sending the new variable to itself and weakening older images. Product supplies the new domain proof directly. For abstraction extract it from the transported product by peeling type changes and weakening. Domain extraction here needs only ordinary end weakening.")
text("Application commutes with substitution by the substitution composition law. Type changes transport because substitution preserves β paths. Using variables as images gives insertion under a binder. Thus inversion of a sorted product recovers the sorted codomain even across weakening. Taking one image to be the actual argument gives the substitution used on page 3.")
section("A necessary failure pattern")
text("If EP fails, Theorem 1 gives an instance with no E,t. The body cannot already have R type B. More strongly, for every C ↠ F, the product Πx:A.F has no R sort at all. Otherwise reduce the body’s type from C to F and take E = F. A counterexample must also rule out all other convertible choices. Confluence alone gives no such formation proof. Whether this failure pattern is possible remains open here.")
text("Poll’s Corollary 13 covers normalizing types. Barthe’s Proposition 24 uses a different abstraction rule. Villatoro’s Theorem 1 starts with a cut-free tree. " + link("Source notes",sources)+"   /   "+proof("Inversion","Repair",64)+"   /   "+proof("Failure test","Repair",134), "UI",10,14,gray)
end()
c.save()
