"""Typeset the full paper and build a separate CC BY 4.0 deposit for Hexagon."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
NAME = "hexagon-source.zip"
REPO = "https://github.com/arturfse/math"
PAPER = "01-susceptibility-peak"
CHECKS = f"{REPO}/blob/main/{PAPER}/source/anc/checks"


def deposit_source(full):
    # Hexagon applies a single license to every file, including embedded code.
    # Remove the listing from the TeX itself. Hiding it in the PDF is insufficient.
    boundary = r"\ifdefined\ShortVersion\else"
    if full.count(boundary) != 1:
        raise ValueError("Expected one boundary before the code appendix")
    body, appendix = full.split(boundary)
    if appendix.count(r"\begin{Certificate}") != 4:
        raise ValueError("Check the four blocks of the Python listing")
    body = body[body.index(r"\newcommand{\DoNotLoadEpstopdf}"):]
    edits = [
        (r"""Appendix~A gives the complete program, also supplied as
\texttt{anc/checks/exact.py}.""",
         rf"""The \href{{{CHECKS}/exact.py}}{{integer verifier \texttt{{exact.py}}}}
implements the calculation below."""),
        (r"The program in Appendix~A starts", r"The program \texttt{exact.py} starts"),
        (r"\verb|anc/checks/arb_verify.py|",
         rf"\href{{{CHECKS}/arb_verify.py}}{{\texttt{{arb\_verify.py}}}}"),
        (r"""The Lean proofs and programs, including the listing in Appendix~A,
are available under the
\href{https://www.apache.org/licenses/LICENSE-2.0}{Apache License 2.0}.""",
         rf"""The \href{{{REPO}/tree/main/{PAPER}/formal}}{{Lean project}} and
\href{{{REPO}/blob/main/{PAPER}/VERIFICATION.md}}{{instructions for reproducing the calculations}}
are available separately on GitHub."""),
    ]
    for old, new in edits:
        if body.count(old) != 1:
            raise ValueError(f"Check the manuscript reference to {old!r}")
        body = body.replace(old, new)
    if any(token in body for token in (r"\begin{Certificate}", r"\appendix",
                                       "Apache License", "ShortVersion", "BEGIN exact.py")):
        raise ValueError("Unexpected reference to the software supplement")
    return body.rstrip() + "\n\\end{document}\n"


def typeset(tree):
    env = dict(os.environ, TZ="UTC", FORCE_SOURCE_DATE="1",
               SOURCE_DATE_EPOCH="1798761600", TEXINPUTS="." + os.pathsep)
    for iteration in range(3):
        command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                   "-no-shell-escape"]
        if iteration < 2:
            command.append("-draftmode")
        process = subprocess.run(command + ["paper.tex"], cwd=tree, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if process.returncode:
            raise RuntimeError(process.stdout.decode(errors="replace")[-2000:])
    log = (tree / "paper.log").read_text(errors="replace")
    for message in ("Warning:", "Overfull", "Missing character:", "undefined references"):
        if message in log:
            raise RuntimeError(next(line for line in log.splitlines() if message in line))
    return tree / "paper.pdf"


def build():
    with TemporaryDirectory() as work:
        root = Path(work)
        full = root / "full"
        full.mkdir()
        shutil.copyfile(PROJECT / "source/paper.tex", full / "paper.tex")
        tex = deposit_source((full / "paper.tex").read_text(encoding="utf-8"))
        archive = root / NAME
        entry = ZipInfo("paper.tex", (2027, 1, 1, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = 0o100644 << 16
        with ZipFile(archive, "w") as package:
            package.writestr(entry, tex.encode("utf-8"), compress_type=ZIP_DEFLATED,
                             compresslevel=9)
        deposit = root / "deposit"
        with ZipFile(archive) as package:
            if package.namelist() != ["paper.tex"] or package.testzip() is not None:
                raise ValueError("Expected a single intact paper.tex")
            package.extractall(deposit)
        full_pdf = typeset(full)
        deposit_pdf = typeset(deposit)
        shutil.copyfile(full_pdf, PROJECT / "paper.pdf")
        shutil.copyfile(deposit_pdf, HERE / "hexagon.pdf")
        shutil.copyfile(archive, HERE / NAME)
        print(f"Wrote paper.pdf, submission/hexagon.pdf and submission/{NAME}")


if __name__ == "__main__":
    build()
