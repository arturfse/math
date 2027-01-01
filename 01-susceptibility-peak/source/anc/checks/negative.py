"""Fault-injection tests. No source, certificate or archive is modified.

Negative tests count only a rejection of the expected kind. A malformed
fixture, unrelated exception or silent success is an error. Every group
runs a positive control before perturbing one input at a time.
"""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
import io
import re
from unittest.mock import patch
import contract as c
import exact

counts = Counter()


def rejects(group, function, *args, error=c.Invalid, reason=None):
    try:
        function(*args)
    except error as ex:
        if reason is not None and str(ex) != reason:
            raise RuntimeError("wrong failure in "+group) from ex
        counts[group] += 1
        return
    raise RuntimeError("accepted corruption in "+group)


def swap(text, old, new):
    c.need(text.count(old) == 1 and old != new, "bad fixture "+old)
    return text.replace(old, new)


def tables(tex):
    c.verify_tables(tex)
    # Isolate row checks from all other guards, including the token lists.
    for header, group in ((c.BHEAD, "Bernstein table"), (c.PHEAD, "peak table")):
        rows = c.table(tex, header)
        for i, row in enumerate(rows):
            fields = row.split("&")
            if header == c.BHEAD:
                lo, hi = fields[0].split(",")
                sign = fields[1]
                toggled = sign.replace("-", "") if "-" in sign else sign.replace("H", "-H")
                deriv = sign.replace("'", "") if "'" in sign else sign.replace("H_p", "H_p'")
                a, b = c.SIGNS[i][2:4]
                edits = [(0, r"\(["+str(Q(a+1, 8))+","+hi),
                         (0, lo+","+str(Q(b+1, 8))+r"]\)"),
                         (1, toggled), (1, deriv), (1, sign.replace("_p", "_q")),
                         (2, str(int(fields[2])+1)),
                         (3, fields[3].replace(str(c.SIGNS[i][-1]), str(c.SIGNS[i][-1]+1)))]
            else:
                edits = [(0, rows[(i+1) % len(rows)].split("&")[0])]
                for k in (1, 2, 3):
                    raw = fields[k].rstrip("\\")
                    for delta in (-1, 1):
                        edits.append((k, fields[k].replace(raw, str(int(raw)+delta))))
            for k, replacement in edits:
                bad = fields[:]
                bad[k] = replacement
                rejects(group, c.verify_tables, swap(tex, row, "&".join(bad)))
            for repl in ("", row+"\n"+row):
                rejects(group, c.verify_tables, swap(tex, row, repl))
        # Keep every number in the file but put it on the wrong row.
        marked = swap(tex, rows[0], "@@SWAP@@")
        switched = swap(marked, rows[1], rows[0]).replace("@@SWAP@@", rows[1])
        rejects(group, c.verify_tables, switched)
    for old, new in [
        (r"\([-3,1]\)    & \(H_p\)", r"\([-3,3]\)    & \(H_p\)"),
        (r"\(-H_p'\) & 765", r"\(H_p'\) & 765"),
        (r"\(-H_p'\) & 765", r"\(-H_p'\) & 755"),
        (r"\(0.00098266\)", r"\(0.00098267\)"),
        (r"\(a\le10^d y\le b\)", r"\(a\le10^{-d}y\le b\)"),
        ("are strict.", "are weak."),
        (r"224<\ls<1.008", r"224>\ls<1.008"),
        (r"\frac{241}{972},\qquad", r"\frac{242}{972},\qquad"),
        (r"-\frac18\qquad(r\ge3)", r"-\frac18\qquad(r\ge4)"),
        (r"We have \(\Phi(3)>11\)", r"We have \(\Phi(3)<11\)"),
        (r"H_\Phi'&<0", r"H_\Phi'&>0"),
    ]:
        rejects("review regressions and conventions", c.verify_tables, swap(tex, old, new))


def outputs():
    for arb in (False, True):
        s = (c.ROOT/"expected"/("arb.txt" if arb else "exact.txt")).read_text()
        c.verify_output(s, arb)
        lines = s.splitlines()
        for i, line in enumerate(lines):
            if arb and i == 0:
                continue  # version information
            for j, field in enumerate(line.split()):
                parts = line.split()
                if re.fullmatch(r"-?\d+", field):
                    parts[j] = str(int(field)+1)
                    if arb and 1 <= i <= 4 and j == 7:
                        parts[j] = "0"  # positive leaf counts may vary
                else:
                    parts[j] = {"H": "H'", "H'": "H", ">": "<"}.get(field, field+"!")
                bad = lines[:]
                bad[i] = " ".join(parts)
                rejects("Arb transcript" if arb else "exact transcript",
                        c.verify_output, "\n".join(bad), arb)
            rejects("missing row", c.verify_output, "\n".join(lines[:i]+lines[i+1:]), arb)


def source_guards(tex):
    py = (c.ROOT/"checks"/"exact.py").read_bytes()
    c.verify_listing(tex, py)
    for start in re.findall(r"\\begin\{Certificate\}\[firstnumber=\d+\]", tex):
        rejects("listing", c.verify_listing, swap(tex, start, start.replace("=", "=2")), py)
    rejects("listing", c.verify_listing, tex, py.replace(b"900, 384", b"899, 384"))
    # Corrupt the two copies simultaneously. Listing comparison alone passes.
    altered = swap(tex, "900, 384, 1 <<", "900, 385, 1 <<")
    changed = py.replace(b"900, 384", b"900, 385")
    c.verify_listing(altered, changed)
    spec = c.parameters()
    c.verify_parameters(spec)
    rejects("synchronized edit", c.check_chunk, "exact.py", "0-globals",
            c.groups("exact.py", changed.decode())["0-globals"], spec)
    # Perturb every occurrence independently, including literals in loops,
    # exponents, radii, indices and binomial transforms. Do not execute mutants.
    for name in spec:
        src = tex if name == "paper.tex" else (c.ROOT/"checks"/name).read_text()
        for key, block in c.groups(name, src).items():
            code = name != "paper.tex"
            scan = c.CODE if code else c.TEX
            view = re.sub(r"(?m)#.*$", lambda m: " "*len(m[0]), block) if code else block
            for m in scan.finditer(view):
                if m[0].isdigit():
                    value = str(int(m[0])+1)
                    group = name+" numbers"
                else:
                    value = "+" if m[0] != "+" else "-"
                    group = "formula and operation tokens"
                bad = block[:m.start()]+value+block[m.end():]
                rejects(group, c.check_chunk, name, key, bad, spec)


def arithmetic(data, p, h):
    # Run the actual mathematical predicates on corrupted numerical witnesses.
    c.verify_raw(data)
    for name, _, digits, lo, hi in c.PEAK:
        scale = 10**digits
        a, b = data[name]
        for pair in ((Q(lo-1, scale), b), (a, Q(hi+1, scale)), (b, a)):
            rejects("raw enclosure", c.verify_raw, dict(data, **{name: pair}))
        for aa, bb, base, width, mult in [
            (a, b, hi+1, 1, scale), (a, b, lo, 0, scale),
            (a, b, lo, hi-lo, 10*scale), (b, a, lo, hi-lo, scale)]:
            rejects("enclose arithmetic", exact.enclose, {}, name, aa, bb,
                    base, width, mult, error=ArithmeticError)
    x, r = c.PEAK[0][3], 10**27
    e, e2 = exact.S >> 139, exact.S**2 >> 110
    exact.isolate(p, h, e, e2, r, x)
    for pp, hh, ep, eh, den, root, why in [
        (p, h, e, e2, r, x+1, "left endpoint"),
        (p, h, e, e2, r, x-1, "right endpoint"),
        (p, h, e, e2, 10*r, x, "right endpoint"),
        (p, [-v for v in h], e, e2, r, x, "left endpoint"),
        (p, h, e, exact.S**2, r, x, "left endpoint"),
        (p, h, 100*exact.S, e2, r, x, "Phi(3)"),
        ([0], h, e, e2, r, x, "Phi(3)")]:
        rejects("root arithmetic", exact.isolate, pp, hh, ep, eh, den, root,
                error=ArithmeticError, reason=why)
    for a, b, q, radius in ((-1, 1, 1, 0), (2, 1, 1, 0), (1, 1, 0, 0), (1, 2, 8, -1)):
        rejects("Horner arithmetic", exact.value, p, a, b, q, radius,
                error=ArithmeticError, reason="Horner domain")
    # Same Bernstein routine on V=2+x^2 with true coefficient floor 10^8.
    with patch.object(exact, "N", 2), redirect_stdout(io.StringIO()):
        v = [2*exact.S**2, 0, exact.S**2]
        good = [v, -8, 8, 1, 10**8, "H"]
        exact.bernstein(*good)
        for k, bad in [(0, v[:-1]), (0, [0, 0, v[-1]]), (1, -7), (2, 9),
                       (1, 8), (3, -1), (3, 0), (4, 10**8+1), (4, 10**8-1),
                       (5, "H'"), (5, "G")]:
            args = good[:]
            args[k] = bad
            rejects("Bernstein arithmetic", exact.bernstein, *args, error=ArithmeticError)


def bad_balls(data, balls):
    from flint import arb
    c.compare_raw(data, balls)
    for name, _, d, a, b in c.PEAK:
        for value in (arb(a-1)/10**d, arb(b+1)/10**d, arb(0, 1)):
            rejects("ball comparisons", c.compare_raw, data, dict(balls, **{name: value}))
    # Two disjoint subintervals of ONE unchanged prescribed target.
    name, _, d, a, b = c.PEAK[1]
    sub = dict(data, g=(Q(a, 10**d), Q(a+1, 10**d)))
    separate = dict(balls, g=arb(b-1)/10**d)
    c.verify_raw(sub)
    c.need(a < separate["g"]*10**d < b, "test must stay in target")
    rejects("ball comparisons", c.compare_raw, sub, separate, reason="ball outside raw interval for g")
    print("PASS negative tests on unrounded balls", counts["ball comparisons"])


def run(data, p, h):
    counts.clear()
    tex = (c.ROOT.parent/"paper.tex").read_text(encoding="utf-8")
    tables(tex)
    outputs()
    source_guards(tex)
    arithmetic(data, p, h)
    for name, total in counts.items():
        print("rejected", name, total)
    print("PASS negative tests", sum(counts.values()))


if __name__ == "__main__":
    run(*exact.main())
