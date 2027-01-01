"""Independent, fixed requirements for the reviewed version of the proof.

These data specify what must be proved. They never provide polynomial
coefficients, signs or enclosures to any of the mathematical computations.
"""
from fractions import Fraction as Q
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
# H or H', orientation, endpoints in eighths, degree, displayed floor.
SIGNS = (
    ("H", 1, -24, 8, 766, 98266),
    ("H'", -1, 7, 9, 765, 57636625),
    ("H", -1, 9, 24, 766, 17212082),
)
# name in the transcript, symbol, decimal scale, lower and upper integers
PEAK = (
    ("lambda", r"\ls", 27, 1008817680289224291912063856, 1008817680289224291912063857),
    ("g", r"\gs", 27, 1134890488069183332694122077, 1134890488069183332694122081),
    ("f", r"\fs", 18, 5403697785910703187, 5403697785910703188),
    ("-g''", r"\cs", 18, 398820358094747696, 398820358094747697),
)
COVERS = ((-24, -8, "H"), (-8, 8, "H"), (7, 9, "-Hprime"), (9, 24, "-H"))
BHEAD = r"Interval & \(V\) & \(d\) & Lower bound\\"
PHEAD = r"\(y\)&\(d\)&\(a\)&\(b\)\\"
ENGINES = ("exact.py", "arb_verify.py", "tails.py", "translated.py",
           "quadrature.py", "figure.py")


class Invalid(RuntimeError):
    """A discrepancy in the certificate data or displayed argument."""


def need(test, what):
    if not test:
        raise Invalid(what)


def table(text, header):
    need(text.count(header) == 1, "table heading")
    part = text.split(header, 1)[1]
    left, sep, body = part.partition(r"\midrule")
    need(sep and not left.strip(), "table preamble")
    middle, sep, rest = body.partition(r"\bottomrule")
    need(sep and rest.lstrip().startswith(r"\end{tabular}"), "table end")
    return [s.strip() for s in middle.splitlines() if s.strip()]


def signs_row(row):
    name, sign, a, b, d, floor = row
    domain = "["+str(Q(a, 8))+","+str(Q(b, 8))+"]"
    poly = ("-" if sign < 0 else "")+"H_p"+name[1:]
    return (r"\("+domain+r"\)&\("+poly+r"\)&"+str(d)
            +r"&\(0."+str(floor).zfill(8)+r"\)\\")


def peak_row(row):
    _, label, digits, a, b = row
    return r"\("+label+r"\)&"+str(digits)+"&"+str(a)+"&"+str(b)+r"\\"


def verify_tables(text):
    # Compare complete rows in order. Only padding around & is immaterial.
    actual = [re.sub(r"\s*&\s*", "&", s) for s in table(text, BHEAD)]
    need(actual == [signs_row(r) for r in SIGNS], "Bernstein rows")
    need(table(text, PHEAD) == [peak_row(r) for r in PEAK], "peak rows")
    caption = (r"\(a\le10^d y\le b\). Both endpoints for \(\ls\) are strict.")
    need(text.count(caption) == 1, "scale and endpoint convention")
    need(text.count(r"1.008817680289224<\ls<1.008817680289225.") == 1,
         "theorem location")
    need(text.count(r"r^2g'(-r)>\frac{241}{972},\qquad") == 1 and
         text.count(r"r^2g'(r)<-\frac18\qquad(r\ge3).") == 1, "tail statement")
    need(text.count(r"We have \(\Phi(3)>11\), and") == 1, "normalization")
    for term in (r"H_\Phi&>0 &&\text{on }[-3,1],\\",
                 r"H_\Phi'&<0 &&\text{on }[7/8,9/8],\\",
                 r"H_\Phi&<0 &&\text{on }[9/8,3]."):
        need(text.count(term) == 1, "compact proposition")


def verify_listing(text, source):
    blocks = re.findall(r"\\begin\{Certificate\}\[firstnumber=(\d+)\]\n"
                        r"(.*?)\n\\end\{Certificate\}", text, re.S)
    need(len(blocks) == 4, "incomplete listing")
    pos = 1
    for start, block in blocks:
        need(int(start) == pos, "listing line numbers")
        pos += block.count("\n")+3
    joined = "\n\n\n".join(x for _, x in blocks)+"\n"
    need(joined.encode("utf-8") == source, "listing content")


def verify_output(out, arb=False):
    lines = out.splitlines()
    need(len(lines) == (6 if arb else 5) + len(PEAK), "transcript length")
    if arb:
        need(re.fullmatch(r"python-flint \S+ FLINT \S+", lines[0]), "Arb header")
        for (a, b, mode), line in zip(COVERS, lines[1:5]):
            need(re.fullmatch("cover x 8 %d %d %s leaves [1-9][0-9]*" %
                              (a, b, mode), line), "Arb cover")
    else:
        for i, (name, sign, a, b, degree, lower) in enumerate(SIGNS):
            want = "Bernstein %s %d %d %d 8 %d 100000000 %d" % (
                name, sign, a, b, degree, lower)
            need(lines[i] == want, "Bernstein transcript")
        need(lines[3] == "Phi 3 > 11", "normalization transcript")
    for row, line in zip(PEAK, lines[-len(PEAK)-1:-1]):
        name, _, d, a, b = row
        need(line == "%s x %d %d %d" % (name, 10**d, a, b), "peak transcript")
    need(lines[-1] == ("PASS Arb" if arb else "PASS exact"), "completion")


def verify_raw(data):
    need(set(data) == {row[0] for row in PEAK}, "raw keys")
    for name, _, digits, a, b in PEAK:
        l, h = data[name]
        need(type(l) is Q and type(h) is Q, "non-rational endpoint")
        need(0 < a <= l*10**digits <= h*10**digits <= b, "raw endpoints")
        if name == "lambda":
            need((l, h) == (Q(a, 10**digits), Q(b, 10**digits)), "root bracket")


def compare_raw(data, balls):
    """Check full balls strictly inside rational bounds without converting to float."""
    verify_raw(data)
    need(set(data) == set(balls), "ball keys")
    for name, (l, h) in data.items():
        y = balls[name]
        need(l.numerator < y*l.denominator and y*h.denominator < h.numerator,
             "ball outside raw interval for "+name)


# A separate guard against parameter drift in code and formulas. The human-
# readable token lists are frozen with the revision and never refreshed by
# packaging. They supplement (and do not replace) the arithmetic checks.
CODE = re.compile(r"[0-9]+|<<|>>|//|\*\*|<=|>=|==|!=|[-+*/%<>]|\b(?:min|max|ceildiv|isqrt|range|reversed|and|or|not)\b")
TEX = re.compile(r"[0-9]+|\\(?:leq?|geq?|lt|gt|pm|infty|lfloor|lceil|rfloor|rceil|sqrt|frac|tfrac|eta|Phi|Psi|Delta|ls|gs|cs|fs)\b|[=<>+*/^'-]")


def groups(name, source):
    # Localize code discrepancies by function. Ignore comments. For TeX,
    # use sections before the bibliography, including the two figure blocks.
    if name == "paper.tex":
        need(r"\begin{thebibliography}" in source, "bibliography boundary")
        chunks = source.split(r"\begin{thebibliography}")[0].split(r"\sect{")
        return {"section-"+str(i): s for i, s in enumerate(chunks)}
    chunks = re.split(r"(?m)^(?=def )", source)
    return {str(i)+"-"+(s[4:].split("(")[0] if i else "globals"): s
            for i, s in enumerate(chunks)}


def tokens(name, chunk):
    if name == "paper.tex":
        return TEX.findall(chunk)
    return CODE.findall(re.sub(r"(?m)#.*$", "", chunk))


def check_chunk(name, key, chunk, spec):
    need(" ".join(tokens(name, chunk)) == spec[name][key], name+" "+key)


def parameters():
    return json.loads((ROOT/"checks"/"parameters.json").read_text(encoding="utf-8"))


def verify_parameters(spec):
    need(set(spec) == set(ENGINES) | {"paper.tex"}, "file set")
    for name in spec:
        path = ROOT.parent/name if name == "paper.tex" else ROOT/"checks"/name
        pieces = groups(name, path.read_text(encoding="utf-8"))
        need(set(pieces) == set(spec[name]), "group set in "+name)
        for key, chunk in pieces.items():
            check_chunk(name, key, chunk, spec)
