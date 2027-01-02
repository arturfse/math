"""Reproduce the 45-statement cross-check of a trusted Gichev checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

from check import ROOT, KERNELS, QUOT, PRIMITIVES, digest, require

CONFIG = json.loads((ROOT / "comparator/full.json").read_text())
NAMES = CONFIG["theorem_names"]
G = "ForgetDB.Harmonics.Signed.Gichev."
# Original statement file, old fragment, replacement, theorem, expected mismatch.
CONTROLS = {
    "ZeroVelocity": ("Signed", "v ≠ 0 ∧ HasDerivAt", "v = 0 ∧ HasDerivAt",
                     G + "gichev_complete", G + "nodalLines"),
    "WrongDivisor": ("Spectrum", "D.natAbs ∣ k.gcd l", "D.natAbs ≤ k.gcd l",
                     G + "Spectrum.shared_spectrum", G + "Spectrum.shared_spectrum"),
    "WrongThreshold": ("Circles", "↔ n ≤ 4", "↔ n ≤ 5",
                       "Conic.circles_iff", "Conic.circles_iff"),
    "WrongMinimum": ("Sphere", "if n=m then 2*n else", "if n=m then 2*n+1 else",
                     "SplitRoots.sphere_table", "SplitRoots.minimum"),
}


def configuration(module):
    if module not in CONTROLS:
        return CONFIG
    return dict(CONFIG, challenge_module=module, theorem_names=[CONTROLS[module][3]])


def export(module, temp, direct):
    config = configuration(module)
    if module in CONTROLS:
        source, old, new, _, _ = CONTROLS[module]
        content = (ROOT / "Reference" / (source + ".lean")).read_text()
        require(old in content, "Control pattern has changed in " + source)
        altered = temp / (module + ".lean")
        altered.write_text(content.replace(old, new, 1))
        sp.run(["lean", "--root=" + str(temp), "-o", str(altered.with_suffix(".olean")),
                str(altered)], env=direct, cwd=ROOT, check=True)
    print("Exporting", module, flush=True)
    targets = QUOT + config["theorem_names"] + CONFIG["permitted_axioms"] + PRIMITIVES
    output = temp / (module + ".ndjson")
    with output.open("wb") as stream:
        sp.run(["leanexport", module, "--", *targets], cwd=ROOT, env=direct,
               stdout=stream, check=True)
    return digest(output)


def compare(module, temp, folder, env, six):
    config = temp / (module + ".json")
    config.write_text(json.dumps(configuration(module)))
    cmd = ["lake", "comparator", "--config=" + str(config), "--inadvisably-no-sandbox",
           "--challenge-from-export=" + str(temp / (module + ".ndjson")),
           "--solution-from-export=" + str(temp / "FullSolution.ndjson"), "--json"]
    if module == "FullChallenge" and six:
        cmd.append("--paranoid")
    print("Comparing", module, flush=True)
    with (folder / config.name).open("wb") as stream:
        rc = sp.run(cmd, env=env, cwd=ROOT, stdout=stream).returncode
    require(rc == int(module in CONTROLS), "Inspect " + str(folder / config.name))
    verify_one(module, folder, six)


def verify_one(module, folder, six):
    value = json.loads((folder / (module + ".json")).read_text())
    report = value["report"]
    require(report["config"] == configuration(module), module + " configuration mismatch")
    result = report["compare_statements"]
    if module in CONTROLS:
        name = CONTROLS[module][4]
        message = result["output"]["str"]["string"]
        require(value["judgement"] == result["judgement"] == "failure"
                and message.endswith("'" + name + "'") and "not match" in message,
                module + " did not detect the expected change: " + message)
        print("Rejected", module, "at", name, flush=True)
        return
    require(value["judgement"] == "accepted" and result["judgement"] ==
            report["check_axioms"]["judgement"] == "success", "Comparison failed")
    expected = KERNELS if six else {"Lean default"}
    for k in expected:
        require(report["kernel_reports"][k]["judgement"] == "success", "Kernel failed " + k)
    print("Accepted", len(NAMES), "targets with", len(expected), "kernel checks", flush=True)


def catalogue():
    rows = (ROOT.parent / "STATEMENTS.md").read_text().splitlines()
    modules, numbers = {}, []
    for line in rows:
        if not line.startswith("|") or "[\x60" not in line:
            continue
        fields = line.split("|")
        if fields[1].strip():
            numbers.append(int(fields[1]))
        match = re.search(r"\[\x60([^\x60]+)\x60\]\(formal/([^)]+)\.lean#L(\d+)\)", fields[3])
        require(match, "Missing proof link")
        short, path, position = match.groups()
        name = short if short in NAMES else G + short
        require(name in NAMES and name not in modules, "Nonunique entry: " + name)
        actual = (ROOT / (path + ".lean")).read_text().splitlines()[int(position)-1]
        require(name.split(".")[-1] in actual, "Stale proof link: " + name)
        modules[name] = path.replace("/", ".")
    require(numbers == list(range(1, 24)) and set(modules) == set(NAMES),
            "The 23 rows do not match the target list")
    return modules


def check_sources():
    require(len(NAMES) == len(set(NAMES)) == 45, "Unexpected number of theorems")
    pinned = json.loads((ROOT / "comparator.json").read_text())
    require(len(pinned["theorem_names"]) == 12 and set(pinned["theorem_names"]) <= set(NAMES),
            "Missing target in the original comparison")
    require(CONFIG["challenge_module"] == "FullChallenge" and
            CONFIG["solution_module"] == "FullSolution" and not CONFIG["definition_names"]
            and set(CONFIG["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "Unexpected comparison configuration")
    files = sorted((ROOT / "Reference").glob("*.lean")) + [ROOT / "FullChallenge.lean"]
    count = 0
    for src in files:
        text = src.read_text()
        count += len(re.findall(r"\bsorry\b", text))
        for module in re.findall(r"(?m)^(?:public )?import (\S+)", text):
            require(module.startswith(("Mathlib.", "Reference.")), "Unexpected import: " + module)
    require(count == len(NAMES), "Expected one reference placeholder per target")
    return catalogue()


def audit(module, direct, proof_modules):
    """Check where each target actually lives, not just where the index points."""
    is_proof = module == "FullSolution"
    bad = (["Reference", "FullChallenge", "Challenge"] if is_proof else
           ["Gichev", "ForgetDB", "FullSolution", "Solution", "Challenge"])
    code = r"""import Lean
import MODULE
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let forbidden := (BLOCK : List String).map String.toName
  let targets := (TARGETS : List String).map String.toName
  let permitted := (AXIOMS : List String).map String.toName
  let mut owners : NameMap Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if forbidden.any (fun n => n.isPrefixOf mod) then throwError "Unexpected import {mod}"
    for decl in data.constants do
      if targets.contains decl.name then owners := owners.insert decl.name mod
  for t in targets do
    let some info := env.find? t | throwError "No declaration {t}"
    unless info.isTheorem do throwError "Wrong declaration kind for {t}"
    let some owner := owners.find? t | throwError "No owner for {t}"
    let axs ← collectAxioms t
    if PROOF then
      for ax in axs do
        unless permitted.contains ax do throwError "Unapproved axiom for {t}: {ax}"
    else
      unless axs.contains (String.toName "sorryAx") do throwError "Expected a statement stub at {t}"
    IO.println s!"{t} {owner}"
"""
    for key, value in [("MODULE", module), ("BLOCK", json.dumps(bad)), ("TARGETS", json.dumps(NAMES)),
                       ("AXIOMS", json.dumps(CONFIG["permitted_axioms"])),
                       ("PROOF", "true" if is_proof else "false")]:
        code = code.replace(key, value)
    result = sp.run(["lean", "--stdin"], input=code, env=direct, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT, cwd=ROOT)
    require(result.returncode == 0, result.stdout)
    owners = dict(line.split() for line in result.stdout.splitlines())
    require(set(owners) == set(NAMES), "Missing target owners in " + module)
    if is_proof:
        require(owners == proof_modules, str(set(owners.items()) ^ set(proof_modules.items())))
    else:
        require(all(m.startswith("Reference.") for m in owners.values()), "Wrong reference root")
    print("Verified origins of all targets in", module, flush=True)
    return owners


def fingerprints():
    roots = ("Gichev", "ForgetDB", "Reference")
    paths = [p for name in roots for p in (ROOT / name).rglob("*.lean")]
    paths.extend(ROOT.glob("*.lean"))
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
                 "comparator/full.json", "comparator/check.py", "comparator/check_full.py"):
        paths.append(ROOT / name)
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in sorted(paths)}


def save(folder, origins, exports, sources):
    for name, value in [("origins", origins), ("exports", exports), ("sources", sources)]:
        (folder / (name + ".json")).write_text(json.dumps(value, indent=2) + "\n")


def validate(folder, six, proof_modules):
    def load(name):
        return json.loads((folder / (name + ".json")).read_text())

    require(load("sources") == fingerprints(), "Source files differ from recorded run")
    owners = load("origins")
    require(owners["FullSolution"] == proof_modules, "Incorrect source catalogue")
    reference = owners["FullChallenge"]
    require(set(reference) == set(NAMES) and
            all(x.startswith("Reference.") for x in reference.values()),
            "Incorrect reference catalogue")
    for t, m in reference.items():
        name = t.split(".")[-1]
        text = (ROOT / (m.replace(".", "/") + ".lean")).read_text()
        require(re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M),
                "Missing reference: " + t)
    exports = load("exports")
    require(set(exports) == {"FullChallenge", "FullSolution", *CONTROLS} and
            all(re.fullmatch(r"[a-f0-9]{64}", s) for s in exports.values()),
            "Invalid export inventory")
    for m in ["FullChallenge", *CONTROLS]:
        verify_one(m, folder, six)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-saved", action="store_true",
                        help="validate the supplied reports and source hashes without rebuilding")
    parser.add_argument("--out", type=Path, default=ROOT / ".lake/comparison-full",
                        help="output folder for fresh reports")
    parser.add_argument("--six", action="store_true", help="run all six bundled checkers")
    args = parser.parse_args()
    proofs = check_sources()
    saved = ROOT / "verification/comparator-full"
    if args.check_saved:
        print("Checking saved reports and source hashes. No proof replay.")
        validate(saved, True, proofs)
        return
    folder = args.out.resolve()
    require(folder != saved.resolve(), "Use a different directory for fresh reports")
    folder.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    prefix = sp.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    version = sp.check_output(["lean", "--version"], env=env, cwd=ROOT, text=True).strip()
    require("version 4.37.1," in version, version)
    print(version, flush=True)
    initial = fingerprints()
    sp.run(["lake", "build", "FullSolution", "FullChallenge"], env=env, cwd=ROOT, check=True)
    lp = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], env=env, cwd=ROOT,
                         text=True).strip()
    with TemporaryDirectory(prefix="gichev45-") as tmp:
        temp = Path(tmp).resolve()
        direct = dict(env, LEAN_PATH=str(temp) + os.pathsep + lp)
        origins = {m: audit(m, direct, proofs) for m in ["FullChallenge", "FullSolution"]}
        exports = {}
        for module in ["FullSolution", "FullChallenge", *CONTROLS]:
            exports[module] = export(module, temp, direct)
            if module != "FullSolution":
                compare(module, temp, folder, env, args.six)
                (temp / (module + ".ndjson")).unlink()
    require(initial == fingerprints(), "Source files changed during the comparison")
    save(folder, origins, exports, initial)
    print("Reports saved in", folder)


if __name__ == "__main__":
    main()
