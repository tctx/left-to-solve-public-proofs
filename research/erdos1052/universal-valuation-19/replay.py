#!/usr/bin/env python3
"""Replay the 257-exponent proof from Lean source against pinned formal-conjectures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

sources = Path(__file__).resolve().parent
manifest = json.loads((sources / "sources.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("formal_conjectures", nargs="?", type=Path)
parser.add_argument("--hashes-only", action="store_true")
parser.add_argument("--build-dir", type=Path, default=sources / ".replay")
args = parser.parse_args()
for relative, expected in manifest["sha256"].items():
    actual = hashlib.sha256((sources / relative).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"Source checksum failed for {relative}")
if args.hashes_only:
    print(f"Verified {len(manifest['order'])} Lean source checksums")
    raise SystemExit()
if args.formal_conjectures is None:
    parser.error("supply the pinned formal-conjectures checkout, or use --hashes-only")
project = args.formal_conjectures.resolve()
def output(cmd):
    return subprocess.check_output(cmd, cwd=project, text=True).strip()
if output(["git", "rev-parse", "HEAD"]) != manifest["formal_conjectures"]:
    raise SystemExit("The formal-conjectures commit differs from the source manifest")
if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise SystemExit("Unexpected Lean toolchain")
subprocess.run(["lake", "build", "FormalConjectures.ErdosProblems.«1052»"], cwd=project, check=True)
build = args.build_dir.resolve()
build.mkdir(parents=True, exist_ok=True)
lean = output(["lake", "env", "which", "lean"])
paths = [build, *(project / p for p in output(["lake","env","printenv","LEAN_PATH"]).split(os.pathsep) if p)]
env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, paths))}
required = {
    "UniversalTenAudit": "Universal257Exponent.divides",
    "Universal257Exponent524288": "Universal257Exponent.divides_524288",
}
for module in manifest["order"]:
    name = Path(*module.split("."))
    obj = (build / name).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    source = (sources / name).with_suffix(".lean")
    print(f"Checking {module}", flush=True)
    command = [lean,"-j1","-DElab.async=false","-R",str(sources),"-o",str(obj),str(source)]
    result = subprocess.run(command,cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (obj.parent/(obj.stem+".log")).write_text(result.stdout)
    if result.returncode or "sorryAx" in result.stdout:
        raise SystemExit(f"Kernel verification failed for {module}. See {obj.with_suffix('.log')}")
    if module in required:
        declaration = required[module]
        marker = f"'{declaration}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if marker not in result.stdout:
            raise SystemExit(f"Missing expected axiom audit for {declaration}")
        print(marker)
