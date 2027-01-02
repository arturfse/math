"""Check the formalization of degree-two Rossby-Haurwitz waves on trusted local sources using Lean 4.37.1."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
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
TARGETS = QUOT + NAMES + CONFIG["permitted_axioms"] + PRIMITIVES
CONTROLS = {
    "Threshold": ("area {x | s < g x}", "area {x | s + 1 < g x}", "Rearrangement"),
    "Pole": ("L north = north ∧", "L north = -north ∧", "PolarCongruent"),
    "Sign": (":= -f (move (flip 2) x)", ":= f (move (flip 2) x)", "equatorial"),
}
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


def validate(folder, six=True):
    require(len(NAMES) == len(set(NAMES)) == 28, "Unexpected theorem list")
    require(CONFIG["challenge_module"] == "Challenge" and CONFIG["solution_module"] == "Solution"
            and not CONFIG["definition_names"] and set(CONFIG["permitted_axioms"]) ==
            {"propext", "Classical.choice", "Quot.sound"}, "Unexpected configuration")
    for name in ["Challenge", *CONTROLS]:
        value = json.loads((folder / (name + ".json")).read_text())
        report = value["report"]
        config = dict(CONFIG, challenge_module=name)
        require(report["config"] == config, name + " configuration mismatch")
        compare = report["compare_statements"]
        if name in CONTROLS:
            require(value["judgement"] == compare["judgement"] == "failure"
                    and CONTROLS[name][2] in compare["output"]["str"]["string"],
                    name + " was not rejected for the expected reason")
            print("Rejected", name, "at", CONTROLS[name][2])
            continue
        require(value["judgement"] == "accepted" and compare["judgement"] ==
                report["check_axioms"]["judgement"] == "success", "Comparison failed")
        expected = KERNELS if six else {"Lean default"}
        for k in expected:
            require(report["kernel_reports"][k]["judgement"] == "success", "Kernel failed " + k)
        print("Accepted", len(NAMES), "targets with", len(expected), "kernel checks")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake/comparison")
    parser.add_argument("--check-saved", action="store_true", help="read the archived six-checker reports")
    parser.add_argument("--six", action="store_true", help="run the bundled additional kernels")
    args = parser.parse_args()
    if args.check_saved:
        validate(ROOT / "verification/comparator")
        return
    folder = args.out.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    prefix = sp.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    version = sp.check_output(["lean", "--version"], env=env, text=True).strip()
    require("version 4.37.1," in version, version)
    print(version, flush=True)
    sp.run(["lake", "build", "Solution", "Challenge"], env=env, cwd=ROOT, check=True)
    lp = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], env=env, cwd=ROOT, text=True).strip()
    with TemporaryDirectory(prefix="rossby-") as tmp:
        tmp = Path(tmp).resolve()
        direct = dict(env, LEAN_PATH=str(tmp) + os.pathsep + lp)
        source = (ROOT / "Challenge.lean").read_text()
        exports = {}
        for module in ["Solution", "Challenge", *CONTROLS]:
            if module in CONTROLS:
                old, new, _ = CONTROLS[module]
                require(source.count(old) == 1, "Control pattern has changed")
                altered = tmp / (module + ".lean")
                altered.write_text(source.replace(old, new))
                sp.run(["lean", "--root=" + str(tmp), "-o", str(altered.with_suffix(".olean")),
                        str(altered)], env=direct, cwd=ROOT, check=True)
            print("Exporting", module, flush=True)
            output = tmp / (module + ".ndjson")
            with output.open("wb") as stream:
                sp.run(["leanexport", module, "--", *TARGETS], cwd=ROOT, env=direct,
                       stdout=stream, check=True)
            exports[module] = digest(output)
            if module == "Solution":
                continue
            config = tmp / (module + ".json")
            config.write_text(json.dumps(dict(CONFIG, challenge_module=module)))
            cmd = ["lake", "comparator", "--config=" + str(config), "--inadvisably-no-sandbox",
                   "--challenge-from-export=" + str(output),
                   "--solution-from-export=" + str(tmp / "Solution.ndjson"), "--json"]
            if module == "Challenge" and args.six:
                cmd.append("--paranoid")
            print("Comparing", module, flush=True)
            with (folder / config.name).open("wb") as stream:
                rc = sp.run(cmd, env=env, cwd=ROOT, stdout=stream).returncode
            require(rc == int(module in CONTROLS), "Inspect " + config.name)
        (folder / "exports.json").write_text(json.dumps(exports, indent=2) + "\n")
    validate(folder, args.six)


if __name__ == "__main__":
    main()
