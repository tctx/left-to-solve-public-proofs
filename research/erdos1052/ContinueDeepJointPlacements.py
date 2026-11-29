"""Replay every surviving level-four placement with larger certified cutoffs."""
import ast
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
data=root/'joint-deep-fast'
for j in map(int,sys.argv[1:]):
    active=[]
    logs=sorted(data.glob(f'j{j}-level4-case*.log'))
    assert logs
    for log in logs:
        last=log.read_text().splitlines()[-1]
        assert last.startswith('unresolved indices: ')
        indices=ast.literal_eval(last.partition(': ')[2])
        outputs=sorted(data.glob(log.stem+'-*.json'))
        assert len(outputs)==len(indices) and all(k==j for k in indices)
        active.extend(outputs)
    for level,(limit,depth) in enumerate(((10**25,100),(10**28,120),(10**31,160)),5):
        if not active:break
        next_round=[]
        for k,prior in enumerate(active):
            stem=f'j{j}-level{level}-case{k}'
            log=data/(stem+'.log')
            names=str(data/(stem+'-{placement}.json'))
            cmd=[sys.executable,'FastExpandedJointCascade.py','--indices',str(j),'--limit',str(limit),'--depth',str(depth),'--out',names,'--radius','1/1208925819614629174706176','--carry',str(prior)]
            with log.open('w') as f:subprocess.run(cmd,stdout=f,check=True,cwd=root)
            last=log.read_text().splitlines()[-1]
            assert last.startswith('unresolved indices: ')
            ids=ast.literal_eval(last.partition(': ')[2])
            found=sorted(data.glob(stem+'-*.json'))
            assert len(found)==len(ids) and all(k==j for k in ids)
            next_round.extend(found)
        active=next_round
        print(j,limit,'remaining',len(active),flush=True)
    if active:print(j,'RESIDUAL',flush=True)
