"""Project the certified cells onto index blocks before exact forest checks."""
from pathlib import Path
import json,subprocess,sys,ast
from RotationCellVisits import visit_ids
root=Path(__file__).resolve().parent
lo,hi=map(int,sys.argv[1:])
for arm in ('3967','4111','1783'):
    cover=json.loads((root/f'joint-continuum-{arm}-16.json').read_text())
    live=list(visit_ids(16,cover['indices'],lo,hi,32768))
    print(arm,'rotation candidates',len(live),flush=True)
    for level,(limit,depth) in enumerate(((10**9,20),(10**13,48),(10**16,70)),1):
        ids=root/f"sparse-{arm}-{lo}-{hi}-{level}.json"
        ids.write_text(json.dumps(live))
        log=ids.with_suffix('.log')
        cmd=[sys.executable,'SparseJointCharge.py','--case',arm,'--index-file',str(ids),'--limit',str(limit),'--depth',str(depth),'--bits','80']
        with log.open('w') as f:subprocess.run(cmd,cwd=root,stdout=f,check=True)
        row=log.read_text().splitlines()[-1]
        assert row.startswith('unresolved indices: ')
        keep=ast.literal_eval(row.partition(': ')[2]);assert set(keep)<=set(live)
        live=keep
        print(arm,level,len(live),live[:15],flush=True)
        if not live:break
