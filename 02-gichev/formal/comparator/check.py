"""Compare 45 Gichev statements and four negative controls.

Run only on trusted local sources. The driver builds and exports both sides
before invoking Comparator without its sandbox. Checking saved reports only
reads the source tree and JSON files and does not replay the proof.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())
NAMES = CONFIG["theorem_names"]
QUOT = "Quot Quot.mk Quot.lift Quot.ind".split()
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList "
    "Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam "
    "semiOutParam outParam"
).split()

CHALLENGE = "Challenge"
SOLUTION = "Solution"
SAVED = ROOT / "verification/comparator"
KERNELS = {"Lean default", "Lean paranoid", "nanoda", "lean4lean", "con-leche", "con-ron"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


G = "ForgetDB.Harmonics.Signed.Gichev."
# Each control changes one fragment in one declaration, then checks one target.
# (declaration, old fragment, replacement, target, expected mismatch)
CONTROLS = {
    "ZeroVelocity": ("nodalLines", "v ≠ 0 ∧ HasDerivAt", "v = 0 ∧ HasDerivAt",
                     G + "gichev_complete", G + "nodalLines"),
    "WrongDivisor": ("shared_spectrum", "D.natAbs ∣ k.gcd l", "D.natAbs ≤ k.gcd l",
                     G + "Spectrum.shared_spectrum", G + "Spectrum.shared_spectrum"),
    "WrongThreshold": ("circles_iff", "↔ n ≤ 4", "↔ n ≤ 5",
                       "Conic.circles_iff", "Conic.circles_iff"),
    "WrongMinimum": ("minimum", "if n=m then 2*n else", "if n=m then 2*n+1 else",
                     "SplitRoots.sphere_table", "SplitRoots.minimum"),
}


def altered_source(module):
    owner, old, new, target, _ = CONTROLS[module]
    require(target in NAMES, "Unknown control target " + target)
    source = (ROOT / "Challenge.lean").read_text()
    # The divisibility formula occurs in several theorems. Restrict the
    # replacement to its intended declaration, independent of line numbers.
    pattern = r"(?m)^(?:theorem|def)\s+" + re.escape(owner) + r"\b"
    hits = list(re.finditer(pattern, source))
    require(len(hits) == 1, "Expected one statement or definition named " + owner)
    start = hits[0].end()
    rest = source[start:]
    stop = re.search(r"(?m)^(?:theorem|def|abbrev|end|namespace|section)\b", rest)
    body = rest[:stop.start()] if stop else rest
    require(body.count(old) == 1, "Control pattern has changed in " + owner)
    return source[:start] + body.replace(old, new, 1) + rest[len(body):]


def configuration(module):
    if module not in CONTROLS:
        return CONFIG
    return dict(CONFIG, challenge_module=module, theorem_names=[CONTROLS[module][3]])


def export(module, temp, direct):
    config = configuration(module)
    if module in CONTROLS:
        altered = temp / (module + ".lean")
        altered.write_text(altered_source(module))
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
           "--solution-from-export=" + str(temp / "Solution.ndjson"), "--json"]
    if module == CHALLENGE and six:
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
    require(set(report["kernel_reports"]) == expected, "Unexpected set of kernel reports")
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
        match = re.search(r"\[\x60([^\x60]+)\x60\]\(formal/([^)]+)\.lean#L(\d+)(?:-L\d+)?\)", line)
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
    require(len(NAMES) == len(set(NAMES)) == 45, "Unexpected theorem list")
    require(CONFIG["challenge_module"] == CHALLENGE and CONFIG["solution_module"] == SOLUTION
            and not CONFIG["definition_names"] and set(CONFIG["permitted_axioms"]) ==
            {"propext", "Classical.choice", "Quot.sound"}, "Unexpected comparison configuration")
    source = (ROOT / "Challenge.lean").read_text()
    require((ROOT / "Challenge.lean").stat().st_size <= 100 * 1024 and len(source.splitlines()) <= 1000,
            "Challenge exceeds the Palomar source limits")
    require(re.match(r"module\b", source.lstrip()), "Expected a module header")
    imports = re.findall(r"(?m)^(?:public )?import (\S+)", source)
    require(imports and all(m == "Mathlib" or m.startswith("Mathlib.") for m in imports),
            "Expected standalone Mathlib imports in Challenge")
    require(len(re.findall(r"\bsorry\b", source)) == len(NAMES),
            "Expected one statement placeholder per target")
    for target in NAMES:
        pattern = r"^theorem\s+" + re.escape(target.rsplit(".", 1)[-1]) + r"\b"
        require(re.search(pattern, source, re.M), "Missing Challenge statement " + target)
    for module in CONTROLS:
        altered_source(module)
    return catalogue()


def audit(module, direct, proof_modules):
    """Check where each target actually lives, not just where the index points."""
    is_proof = module == SOLUTION
    bad = (["Reference", "FullChallenge", CHALLENGE] if is_proof else
           ["Gichev", "ForgetDB", "Reference", "FullSolution", "FullChallenge", SOLUTION])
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
    IO.println s!"GICHEV_OWNER {t} {owner}"
"""
    for key, value in [("MODULE", module), ("BLOCK", json.dumps(bad)), ("TARGETS", json.dumps(NAMES)),
                       ("AXIOMS", json.dumps(CONFIG["permitted_axioms"])),
                       ("PROOF", "true" if is_proof else "false")]:
        code = code.replace(key, value)
    result = sp.run(["lean", "--stdin"], input=code, env=direct, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT, cwd=ROOT)
    require(result.returncode == 0, result.stdout)
    owners = dict(line.split()[1:] for line in result.stdout.splitlines()
                  if line.startswith("GICHEV_OWNER "))
    require(set(owners) == set(NAMES), "Missing target owners in " + module)
    if is_proof:
        require(owners == proof_modules, str(set(owners.items()) ^ set(proof_modules.items())))
    else:
        require(set(owners.values()) == {CHALLENGE}, "Wrong reference root")
    print("Verified origins of all targets in", module, flush=True)
    return owners


def fingerprints():
    paths = [p for d in ("Gichev", "ForgetDB") for p in (ROOT / d).rglob("*.lean")]
    paths.extend(ROOT.glob("*.lean"))
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
                 "comparator/check.py"):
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
    require(owners == {SOLUTION: proof_modules, CHALLENGE: dict.fromkeys(NAMES, CHALLENGE)},
            "Incorrect theorem origins")
    exports = load("exports")
    require(set(exports) == {CHALLENGE, SOLUTION, *CONTROLS} and
            all(re.fullmatch(r"[a-f0-9]{64}", s) for s in exports.values()),
            "Invalid export inventory")
    for module in [CHALLENGE, *CONTROLS]:
        verify_one(module, folder, six)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-saved", action="store_true",
                      help="check the archived six-checker reports without running Lean")
    mode.add_argument("--check-sources", action="store_true",
                      help="check the statement catalogue and mutation patterns only")
    parser.add_argument("--out", type=Path,
                        help="report directory, also accepted as input with --check-saved")
    parser.add_argument("--six", action="store_true", help="run all six bundled checkers")
    args = parser.parse_args()
    proofs = check_sources()
    if args.check_sources:
        print("Checked the catalogue and four control edits. No proof replay.")
        return
    if args.check_saved:
        print("Checking saved reports and source hashes. No proof replay.")
        validate((args.out or SAVED).resolve(), True, proofs)
        return
    folder = (args.out or ROOT / ".lake/comparison").resolve()
    require(folder != SAVED.resolve(), "Use a different directory for fresh reports")
    folder.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    prefix = sp.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    version = sp.check_output(["lean", "--version"], env=env, cwd=ROOT, text=True).strip()
    pinned_version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + pinned_version + "," in version, version)
    print(version, flush=True)
    initial = fingerprints()
    sp.run(["lake", "build", SOLUTION, CHALLENGE], env=env, cwd=ROOT, check=True)
    lp = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], env=env, cwd=ROOT,
                         text=True).strip()
    with TemporaryDirectory(prefix="gichev45-") as tmp:
        temp = Path(tmp).resolve()
        direct = dict(env, LEAN_PATH=str(temp) + os.pathsep + lp)
        origins = {m: audit(m, direct, proofs) for m in [CHALLENGE, SOLUTION]}
        exports = {}
        for module in [SOLUTION, CHALLENGE, *CONTROLS]:
            exports[module] = export(module, temp, direct)
            if module != SOLUTION:
                compare(module, temp, folder, env, args.six)
                (temp / (module + ".ndjson")).unlink()
    require(initial == fingerprints(), "Source files changed during the comparison")
    save(folder, origins, exports, initial)
    validate(folder, args.six, proofs)
    print("Reports saved in", folder)


if __name__ == "__main__":
    main()
