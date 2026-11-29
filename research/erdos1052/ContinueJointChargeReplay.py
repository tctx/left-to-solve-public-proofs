"""Extend the public three-arm joint interval certificate using the existing exact verifier."""
import argparse
import ast
import subprocess
import sys
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument("--lo",type=int,default=65537)
p.add_argument("--hi",type=int,default=524288)
p.add_argument("--accelerated",action="store_true")
args=p.parse_args()
root=Path(__file__).resolve().parent
for arm in ("3967","4111","1783"):
    pending=None
    for level,(limit,depth) in enumerate(((10**9,20),(10**13,48),(10**16,65)),1):
        log=root/f"wide-joint-{arm}-{args.lo}-{args.hi}-{level}.log"
        cmd=[sys.executable,str(root/("AcceleratedJointCharge.py" if args.accelerated else "AllLeafJointCharges.py")),"--case",arm,"--limit",str(limit),"--depth",str(depth),"--bits","80","--lo",str(args.lo),"--hi",str(args.hi)]
        if pending is not None:cmd+=["--indices",*map(str,pending)]
        with log.open("w") as out:subprocess.run(cmd,stdout=out,cwd=root,check=True)
        line=log.read_text().splitlines()[-1]
        assert line.startswith("unresolved indices: ")
        pending=ast.literal_eval(line.partition(": ")[2])
        print(arm,level,"remaining",len(pending),"first",pending[:30],flush=True)
        if not pending:break
