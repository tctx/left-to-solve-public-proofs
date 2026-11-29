"""Replay binary prime-index exclusions on the sole-repeated-257 branch."""
from pathlib import Path
from functools import cache
from math import gcd,isqrt,prod
import json,subprocess
base=Path(__file__).resolve().parent
outer=set().union(*(set(map(int,(base/name).read_text().split())) for name in ('split3967-1e16.txt','split4111-1e16.txt','present1783-1e16.txt')))
@cache
def prime(q):
    if q<1000:
        return q>1 and all(q%d for d in range(2,isqrt(q)+1))
    fs=list(map(int,subprocess.check_output(['factor',str(q-1)],text=True).split(':')[1].split()))
    assert prod(fs)==q-1 and all(prime(p) for p in set(fs))
    return any(pow(g,q-1,q)==1 and all(gcd(pow(g,(q-1)//p,q)-1,q)==1 for p in set(fs)) for g in range(2,128))

certs=json.loads((base/'universal257-index-certificates.json').read_text())
for label,record in certs.items():
    l=int(label)
    assert prime(l) and l!=2
    if record==['seed-valuation']:
        assert l==257
        continue
    rule,*path=record
    r=path[0]
    assert r>1 and r%2 and gcd(r,257)==1 and (256**l+1)%(257*r)==0
    if rule=='divisor':
        assert len(path)==1 and (r<=10**15 or r%3==2)
    else:
        assert rule=='path'
        assert all(p not in (2,257) and prime(p) for p in path)
        assert all((p+1)%q==0 for p,q in zip(path,path[1:]))
        assert path[-1]<=10**16 and path[-1] not in outer
missing=[l for l in range(3,402,2) if prime(l) and str(l) not in certs]
assert missing==[241,293,311,349]
print('Verified',len(certs),'excluded odd prime indices through 401. Remaining:',missing)
