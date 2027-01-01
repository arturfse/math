"""Replay the numerical proof, check the manuscript, then inject faults."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
import subprocess
import sys
import contract as c
import exact
import negative

ROOT = c.ROOT


def run(script):
    subprocess.run([sys.executable, "-BO", str(ROOT/"checks"/script)],
                   cwd=ROOT, check=True)


def capture(function):
    output = StringIO()
    with redirect_stdout(output):
        result = function()
    print(output.getvalue(), end="", flush=True)
    return result, output.getvalue()


def verify_table(out, paper):
    c.verify_output(out)
    c.verify_tables(paper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arb", action="store_true", help="run whole-line Arb checks")
    parser.add_argument("--full", action="store_true",
                        help="include Arb, translated polynomials, and quadrature")
    args = parser.parse_args()
    tex = (ROOT.parent/"paper.tex").read_text(encoding="utf-8")
    c.verify_listing(tex, (ROOT/"checks"/"exact.py").read_bytes())
    c.verify_tables(tex)
    c.verify_parameters(c.parameters())
    print("PASS identical listing, complete rows and parameter checks", flush=True)
    (data, p, h), primary = capture(exact.main)
    c.verify_raw(data)
    verify_table(primary, tex)
    c.need(primary == (ROOT/"expected"/"exact.txt").read_text(encoding="utf-8"),
           "primary transcript mismatch")
    print("PASS computed certificate and tables", flush=True)
    run("tails.py")
    run("figure.py")
    negative.run(data, p, h)
    if args.arb or args.full:
        import arb_verify
        balls, other = capture(arb_verify.main)
        c.verify_output(other, arb=True)
        c.verify_output((ROOT/"expected"/"arb.txt").read_text(encoding="utf-8"), arb=True)
        c.compare_raw(data, balls)
        print("PASS four Arb balls strictly inside unrounded rational enclosures")
        negative.bad_balls(data, balls)
    if args.full:
        # Imported last since the separate calculation raises the Arb precision.
        import translated
        extra = translated.main()
        c.compare_raw(data, extra)
        c.need(all(balls[k].contains(extra[k]) for k in balls), "translated comparison")
        print("PASS four translated-method balls in both prior enclosures", flush=True)
        run("quadrature.py")
    print("PASS verification", flush=True)


if __name__ == "__main__":
    main()
