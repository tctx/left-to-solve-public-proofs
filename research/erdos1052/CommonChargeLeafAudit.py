"""Reconcile the final charge lists and mandatory vertices of every surviving placement."""
import ast
import json
from pathlib import Path
from RotationCellVisits import M,log2_band

root=Path(__file__).resolve().parent
possible={}
for arm,names in {
    '3967':['refine-fast-16M-first.log'],
    '4111':['refine-4111-16777216.log','continue-deep-16777216.log'],
    '1783':['deep-1783-16777216.log']
}.items():
    text=(root/f'sparse-{arm}-4194305-16777216-3.log').read_text()
    final=text.splitlines()[-1];assert final.startswith('unresolved indices: ')
    ids=ast.literal_eval(final.partition(': ')[2])
    logs=[r.split() for log in names for r in (root/log).read_text().splitlines()]
    possible[arm]=[j for j in ids if not any(
        (r[:1]==[str(j)] or r[:2]==[arm,str(j)]) and
        (r[-3:]==['remaining','placements','0'] or r[-2:]==['remaining','0']) for r in logs)]
assert possible=={'3967':[],'4111':[7478857,9829987,12604388,15514124],'1783':[]}
records=[]
for j in possible['4111']:
    logs=sorted((root/'joint-deep-fast').glob(f'j{j}-level4-case*.log'))
    assert logs
    for log in logs:
        last=log.read_text().splitlines()[-1];assert last.startswith('unresolved indices: ')
        ids=ast.literal_eval(last.partition(': ')[2])
        outputs=sorted(log.parent.glob(log.stem+'-*.json'))
        assert len(outputs)==len(ids) and all(k==j for k in ids)
        for f in outputs:
            d=json.loads(f.read_text());assert d['j']==j and d['cutoff']==10**22
            records.append(d)
assert [d['j'] for d in records]==possible['4111']
common=set.intersection(*(set(d['must'][0]) for d in records))
assert common=={8864946716671} and 8864946716671+1==2**27*257**2
print('Common mandatory vertex on the R side:',common)
lo,hi=log2_band(257,256)
for d in records:
    j=d['j']; S=8*j+lo*j//M
    assert S==8*j+hi*j//M
    extra=sum(((p+1)&-(p+1)).bit_length()-1 for p in d['must'][0])
    print('D',j,'S',S,'complement binary charge at least',extra)
export=[{k:d[k] for k in ('j','placement','cutoff','must')} for d in records]
(root/'common-charge-leaf-witnesses.json').write_text(json.dumps(export,indent=2)+'\n')
