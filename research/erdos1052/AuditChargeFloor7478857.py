"""Check the coverage of every survivor before the first still-live index."""
import ast
from pathlib import Path
from RotationCellVisits import M,log2_band

root=Path(__file__).resolve().parent
bound=7478857
for arm,logs in {
    '3967':['refine-fast-16M-first.log'],
    '4111':['refine-4111-16777216.log','continue-deep-16777216.log'],
    '1783':['deep-1783-16777216.log']
}.items():
    last=(root/f'sparse-{arm}-4194305-16777216-3.log').read_text().splitlines()[-1]
    assert last.startswith('unresolved indices: ')
    ids=[j for j in ast.literal_eval(last.partition(': ')[2]) if j<bound]
    rows=[row.split() for name in logs for row in (root/name).read_text().splitlines()]
    for j in ids:
        assert any((r[:1]==[str(j)] or r[:2]==[arm,str(j)]) and
                   (r[-3:]==['remaining','placements','0'] or r[-2:]==['remaining','0'])
                   for r in rows), (arm,j)
    print(arm,'unresolved at third cutoff and closed by refinement:',len(ids))
lo,hi=log2_band(257,256)
p=8*bound+lo*bound//M
assert p==8*bound+hi*bound//M==59872921
m=(p+7)//8
while m%2==0 or any(m%d==0 for d in range(3,241,2)):m+=1
assert m==7484123
print('D >=',bound,'S >=',p,'m >=',m,'a >=',8*m)
