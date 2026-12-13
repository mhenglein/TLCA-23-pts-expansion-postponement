"""Historical ReportLab layout. Build the published papers with compile.py."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parents[1]
fonts = Path("/System/Library/Fonts/Supplemental")
for alias, name in [("Text", "STIXTwoText"), ("Head", "Arial Bold"), ("UI", "Arial"),
                    ("Math", "Arial Unicode")]:
    pdfmetrics.registerFont(TTFont(alias, str(fonts / (name + ".ttf"))))
pdfmetrics.registerFontFamily("Text", normal="Text", bold="Head")
navy, teal, gray = "#142D41", "#006658", "#45596C"


def setup(filename, title, commit):
    global c, lean
    out = root / "work" / "reportlab" / filename
    out.parent.mkdir(parents=True, exist_ok=True)
    c = Canvas(str(out), pagesize=(595, 842), invariant=1)
    c.setTitle(title + " | TLCA 23")
    c.setAuthor("TLCA 23 research notes")
    repo = "https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/" + commit + "/"
    lean = repo + "formal/FrontierResearch/"
    return c, repo, repo + "sources/README.md"


def link(label, url):
    return f'<link href="{url}" color="{teal}"><u>{label}</u></link>'
def proof(label, module, line):
    return link(label, lean + module + ".lean#L" + str(line))
def page(num, topic, total=4):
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
    c.drawRightString(535, 40, f"{num}    /    {total}")
    y = 758
def text(s, font="Text", size=12.3, leading=16, color=navy, gap=9, inset=0):
    global y
    for sym in "∃∀⊢→★≡∧↠↔∈≠⊆⇒⁺⇝≤":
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
