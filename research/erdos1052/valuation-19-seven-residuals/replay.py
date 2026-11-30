#!/usr/bin/env python3
"""Verify the shallow valuation-nineteen exclusion using pinned Lean."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("formal_conjectures", type=Path, nargs="?")
args.add_argument("--hashes-only", action="store_true")
args.add_argument("--output", type=Path, default=Path(".replay-seven-ledger"))
options = args.parse_args()
here = Path(__file__).resolve().parent
base = here.parent / "universal-valuation-19"
manifest = json.loads((here / "modules.json").read_text())
modules = []
for module, origin, digest in manifest["order"]:
    root = {"base":base, "65739":here.parent / "valuation-19-index-65739", "518130":here.parent / "valuation-19-index-518130", "eight":here.parent / "valuation-19-eight-residuals", "nine":here.parent / "valuation-19-nine-residuals", "twelve":here.parent / "valuation-19-twelve-shallow", "parent":here, "here":here}[origin]
    relative = Path(*module.split(".")).with_suffix(".lean")
    source = root / relative
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Unexpected contents for {source}")
    modules.append((module, root, relative))
if options.hashes_only:
    print(f"Verified source checksums for {len(modules)} modules.")
    raise SystemExit()
if options.formal_conjectures is None:
    args.error("supply the formal-conjectures checkout, or use --hashes-only")
project = options.formal_conjectures.resolve()
def output(cmd):
    return subprocess.check_output(cmd, cwd=project, text=True).strip()
if output(["git","rev-parse","HEAD"]) != manifest["formal_conjectures"]:
    raise SystemExit("Unexpected formal-conjectures commit")
if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise SystemExit("Unexpected Lean toolchain")
subprocess.run(["lake","build","FormalConjectures.ErdosProblems.«1052»"],cwd=project,check=True)
lean = output(["lake","env","which","lean"])
build = options.output.resolve()
build.mkdir(parents=True,exist_ok=True)
paths = [build, *(project / p for p in output(["lake","env","printenv","LEAN_PATH"]).split(os.pathsep) if p)]
env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,paths))}
for module, root, relative in modules:
    compiled = (build / relative).with_suffix(".olean")
    compiled.parent.mkdir(parents=True,exist_ok=True)
    log = compiled.with_suffix(".log")
    print(f"Checking {module}",flush=True)
    with log.open("w") as stream:
        result = subprocess.run([lean,"-j1","-DElab.async=false","-R",str(root),"-o",str(compiled),str(root/relative)],
                                cwd=project,env=env,stdout=stream,stderr=subprocess.STDOUT)
    text = log.read_text()
    if result.returncode or "sorryAx" in text:
        raise SystemExit(f"Lean verification failed for {module}. See {log}.")
    if module == "K19SevenResiduals":
        expected = "'Official1783Nineteen.third_from_seven' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in text:
            raise SystemExit(f"Unexpected final axiom audit. See {log}.")
        print(expected)
