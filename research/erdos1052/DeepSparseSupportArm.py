"""Exhaust a two-part prefix on a chosen arm and refine all its surviving placements."""
import argparse
import ast
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import sys
from AuditDeepJointCharge import CASES, SCALE, prepare
from FixedPointRotation import bounds

ap=argparse.ArgumentParser()
ap.add_argument("case",choices=CASES)
ap.add_argument("indices",nargs="+",type=int)
args=ap.parse_args()
root=Path(__file__).resolve().parent
out=root/"deep-any-arm"
out.mkdir(exist_ok=True)
for j in args.indices:
    lower,upper=bounds(j)
    raw=int(lower*SCALE)
    if raw != int(upper*SCALE):
        # A shared floor gives exactly the integer used by the independent
        # prefix auditor. Recompute directly on a rounding boundary.
        z=257**j
        raw=(z*SCALE)>>(z.bit_length()-1)
    cut=10**13
    states=[]
    _,steps=prepare(args.case,cut,capture=states)(raw,52)
    buckets=defaultdict(list)
    groups=CASES[args.case][1]
    for chosen,may in states:
        sides=tuple(next(i for i in (0,1) if set(g)<=chosen[i]) for g in groups)
        buckets[sides].append((chosen,may))
    active=[]
    for ix,(sides,ss) in enumerate(buckets.items()):
        must=[set.intersection(*(s[0][i] for s in ss)) for i in (0,1)]
        may=[set.union(*(s[1][i] for s in ss)) for i in (0,1)]
        kids={}
        for arm in must:
            for p in arm:
                n=p+1
                for k in (2,257):
                    while n%k==0:n//=k
                ks=sorted(q for q in arm if n%q==0)
                from math import prod
                assert prod(ks)==n
                kids[str(p)]=ks
        f=out/f"{args.case}-{j}-0-{ix}.json"
        f.write_text(json.dumps(dict(j=j,placement=sides,cutoff=cut,must=list(map(sorted,must)),may=list(map(sorted,may)),known_children=kids)))
        active.append(f)
    print(args.case,j,"prefix",steps,"open states",len(states),"placements",len(active),flush=True)
    for level,(limit,depth) in enumerate(((10**17,65),(10**19,85),(10**22,105),(10**25,145)),1):
        if not active:break
        nextlevel=[]
        for ix,prior in enumerate(active):
            dest=out/f"{args.case}-{j}-{level}-{ix}.json"
            log=dest.with_suffix(".log")
            cmd=[sys.executable,"ConditionalJointForest.py","--carry",str(prior),"--out",str(dest),"--indices",str(j),"--limit",str(limit),"--depth",str(depth),"--radius","1/1208925819614629174706176"]
            with log.open("w") as fd:subprocess.run(cmd,cwd=root,stdout=fd,check=True)
            line=log.read_text().splitlines()[-1]
            assert line.startswith("unresolved indices: ")
            remaining=ast.literal_eval(line.partition(": ")[2])
            if remaining:
                assert remaining==[j] and dest.is_file()
                nextlevel.append(dest)
        active=nextlevel
        print(args.case,j,"cutoff",limit,"remaining",len(active),flush=True)
    if active:print("RESIDUAL",args.case,j,flush=True)
