"""Independently carry every viable placement with outward-rounded target windows."""
from pathlib import Path
import ast
import subprocess
import sys

root=Path(__file__).resolve().parent
out=root/'joint-deep-expanded'
out.mkdir(exist_ok=True)
for j in map(int,sys.argv[1:]):
    active=[None]
    for index,(limit,depth) in enumerate(((10**13,35),(10**17,55),(10**19,75),(10**22,80)),1):
        future=[]
        for k,prior in enumerate(active):
            stem=f"j{j}-level{index}-case{k}"
            names=str(out/(stem+"-{placement}.json"))
            cmd=[sys.executable,"ExpandedJointCascade.py","--indices",str(j),"--limit",str(limit),"--depth",str(depth),"--out",names,"--radius","1/1208925819614629174706176"]
            if prior is not None:cmd+=["--carry",str(prior)]
            with (out/(stem+".log")).open("w") as log:subprocess.run(cmd,cwd=root,check=True,stdout=log)
            lines=(out/(stem+".log")).read_text().splitlines()
            assert lines[-1].startswith("unresolved indices: ")
            survivors=ast.literal_eval(lines[-1].partition(": ")[2])
            found=sorted(out.glob(stem+"-*.json"))
            assert len(found)==len(survivors) and all(x==j for x in survivors)
            future.extend(found)
        active=future
        print(j,"cutoff",limit,"remaining placements",len(active),flush=True)
        if not active:break
    if active:print(j,"RESIDUAL",flush=True)
