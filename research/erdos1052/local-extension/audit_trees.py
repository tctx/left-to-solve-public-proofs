import json,re
from fractions import Fraction as F
from math import prod
from pathlib import Path
assert __debug__
def read(name):return json.loads(Path(name).read_text())
work=read('trees.json')
rows=read('receipt.json');more=read('receipt-b.json')
rows['cases'].update(more['cases']);rows['inventories'].update(more['inventories'])
boxes={k:list(map(int,row.split(',')))[1:] for k,row in re.findall(r'\((\d+),⟨([\d,]+)⟩\)',Path('../K19FineNumbers.lean').read_text())}
h=rows['horizon']
def mass(q):return prod(F(p+1,p) for p in q)
def replay(t,k,q,i):
 assert k<=q
 if t[0]==4:
  assert len(t)==3
  p=pool[i];assert p in q-k
  replay(t[1],k,q-{p},i+1);replay(t[2],k|{p},q,i+1)
 elif t==[0]:assert hi<=mass(k)
 elif t==[1]:
  count=sum(all((v+1)%p for v in k) for p in q)
  assert mass(q)*F(h+1,h-1)**count*F(h-1,h-34)<=lo
 else:
  tag,child,p,v=t
  assert tag==3 and {child,p,v}<=k and p!=v and (p+1)%child==(v+1)%child==0
for case,z in work.items():
 pairs=rows['cases'][case]['pairs']
 assert len(z['select'])==len(pairs) and not z['open']
 lookup={x['id']:x for x in z['trees']}
 for pair,ident in zip(pairs,z['select']):
  tree=lookup[ident];s=tree['side'];small=tree['small'];pool=tree['outer']
  assert small==pair[s] and rows['inventories'][','.join(map(str,small))]['candidates']==pool
  lo,hi=[F(x,2**96) for x in boxes[case][2*s:2*s+2]]
  replay(tree['tree'],set(small),set(small+pool),0)
 print(case,'audited',len(pairs))
