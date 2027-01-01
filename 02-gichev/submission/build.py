"""Rebuild the manuscript and compare it with a fresh typeset of the one-file archive."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
NAME = "hexagon-source.zip"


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
    for message in ("Warning:", "Overfull", "Underfull", "Missing character:", "undefined references"):
        if message in log:
            raise RuntimeError(next(line for line in log.splitlines() if message in line))
    return tree / "paper.pdf"


def build():
    with TemporaryDirectory() as work:
        root = Path(work)
        full = root / "full"
        full.mkdir()
        shutil.copyfile(PROJECT / "source/paper.tex", full / "paper.tex")
        tex = (full / "paper.tex").read_text(encoding="utf-8")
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
        if full_pdf.read_bytes() != deposit_pdf.read_bytes():
            raise RuntimeError("The PDF from the source ZIP differs from the paper")
        shutil.copyfile(full_pdf, PROJECT / "paper.pdf")
        shutil.copyfile(deposit_pdf, HERE / "hexagon.pdf")
        shutil.copyfile(archive, HERE / NAME)
        print(f"Wrote paper.pdf, submission/hexagon.pdf and submission/{NAME}")


if __name__ == "__main__":
    build()
