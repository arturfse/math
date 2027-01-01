"""Compare the release proof with a separate statement. Run on trusted inputs only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
THEOREM = "Susceptibility.Graph.theorem11"
MODULE = "Susceptibility.Graph.Article"
EXPECTED = "Susceptibility.Graph.Excursion"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# Built-in and primitive declarations exported by Lake 4.37.1 (Lake/CLI/Check.lean).
QUOT = "Quot Quot.mk Quot.lift Quot.ind".split()
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList "
    "Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam "
    "semiOutParam outParam"
).split()


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def export(project, env, module, output):
    print("Exporting", module, flush=True)
    subprocess.run(["lake", "build", module], cwd=project, env=env, check=True)
    with output.open("wb") as stream:
        subprocess.run(["lake", "env", "leanexport", module, "--", *QUOT, THEOREM,
                        *AXIOMS, *PRIMITIVES], cwd=project, env=env, stdout=stream, check=True)


def challenge(folder, env, changed):
    # The expected type lives in a separate project. Its only import is Mathlib.
    # The module name fixes the names of the recurrence's auxiliary declarations.
    folder.mkdir()
    for item in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]:
        shutil.copyfile(PROJECT / item, folder / item)
    (folder / ".lake").mkdir()
    (folder / ".lake/packages").symlink_to((PROJECT / ".lake/packages").resolve(),
                                          target_is_directory=True)
    src = (HERE / "Expected.lean.in").read_text(encoding="utf-8")
    require(src.count("@EXPECTED@") == 1 and src.count("x^3 / 6") == 1,
            "Unexpected specification")
    if changed:
        src = src.replace("x^3 / 6", "x^3 / 7")
    target = folder / "Susceptibility/Graph/Excursion.lean"
    target.parent.mkdir(parents=True)
    # Only the temporary question needs a hole. The candidate proof is built separately.
    target.write_text(src.replace("@EXPECTED@", "by sorry"), encoding="utf-8")
    export(folder, env, EXPECTED, folder / "challenge.ndjson")


def compare(folder, records, env, changed, six):
    name = "control" if changed else "six" if six else "default"
    question, answer = folder / "challenge.ndjson", folder.parent / "solution.ndjson"
    config = json.loads((HERE / "six.json").read_text(encoding="utf-8"))
    require(config["theorem_names"] == [THEOREM] and config["permitted_axioms"] == AXIOMS
            and config["challenge_module"] == EXPECTED and config["solution_module"] == MODULE,
            "Unexpected target or axiom list")
    if not six:
        del config["external_kernels"]
    cfg = folder / "config.json"
    write_json(cfg, config)
    command = ["lake", "comparator", "--config=" + str(cfg), "--inadvisably-no-sandbox",
               "--challenge-from-export=" + str(question),
               "--solution-from-export=" + str(answer), "--json"]
    print("Running Comparator:", name, flush=True)
    path = records / (name + ".json")
    with path.open("wb") as out:
        rc = subprocess.run(command, cwd=PROJECT, env=env, stdout=out).returncode
    result = json.loads(path.read_text(encoding="utf-8"))
    report = result["report"]
    require(result["sandboxed"] is False and report["config"] == config, "Unexpected context")
    match = report["compare_statements"]
    if changed:
        message = "Const does not match between challenge and target 'Susceptibility.Graph.kernel'"
        require(rc == 1 and result["judgement"] == "failure" and match["judgement"] == "failure"
                and match["output"]["str"]["string"] == message, "Unexpected control result")
        print("Control passed. The cubic coefficient mismatch was detected.", flush=True)
    else:
        require(rc == 0 and result["judgement"] == "accepted"
                and match["judgement"] == report["check_axioms"]["judgement"] == "success",
                "Comparison failed. See " + str(path))
        kernels = report["kernel_reports"]
        expected = {"Lean default"}
        if six:
            expected.update(["Lean paranoid", "nanoda", "lean4lean", "con-leche", "con-ron"])
        require(set(kernels) == expected
                and all(v["judgement"] == "success" for v in kernels.values()),
                "Kernel checks incomplete")
        print("Accepted:", ", ".join(sorted(kernels)), flush=True)
    write_json(records / (name + "-inputs.json"),
               {p.name: digest(p) for p in (question, answer, cfg, path)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--six", action="store_true", help="run six checkers in sequence")
    parser.add_argument("--out", type=Path, help="new directory for the reports")
    args = parser.parse_args()
    records = (args.out or PROJECT / ".lake" / "comparison").resolve()
    records.mkdir(parents=True, exist_ok=args.out is None)
    env = dict(os.environ, LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=PROJECT, text=True).strip()
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    require("version 4.37.1," in version, version)
    print(version, flush=True)
    subprocess.run(["bash", "check-graph.sh", "--cache-only"], cwd=PROJECT, env=env, check=True)
    with tempfile.TemporaryDirectory(prefix="peak-") as work:
        root = Path(work).resolve()
        export(PROJECT, env, MODULE, root / "solution.ndjson")
        for changed in [True, False]:
            folder = root / ("control" if changed else "expected")
            challenge(folder, env, changed)
            compare(folder, records, env, changed, args.six and not changed)
    print("Reports:", records)


if __name__ == "__main__":
    main()
