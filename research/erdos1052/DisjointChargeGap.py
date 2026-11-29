"""Certified first possible charge of a disjoint fibre using mandatory-label masses."""
from fractions import Fraction
from math import prod
import argparse,json
from pathlib import Path
from functools import cache
from FixedPointRotation import bounds

BITS=160
M=1<<BITS
PREC=1<<512

@cache
def logband(x):
    assert 1<=x<=2
    if x==2:return M,M
    lo=x.numerator*PREC//x.denominator
    hi=-(-x.numerator*PREC//x.denominator)
    prefix=0
    for i in range(BITS):
        lower=lo*lo//PREC
        upper=-(-hi*hi//PREC)
        if lower<2*PREC<=upper:
            return prefix<<(BITS-i),(prefix+1)<<(BITS-i)
        bit=int(lower>=2*PREC)
        if bit:lower//=2;upper=(upper+1)//2
        prefix=2*prefix+bit;lo,hi=lower,upper
    return prefix,prefix+1

def floors(n,m,a,b):
    # Sum floor((a*i+b)/m) for i=0,...,n-1.
    ans=0
    while True:
        aq,a=divmod(a,m);bq,b=divmod(b,m)
        ans+=aq*(n*(n-1)//2)+bq*n
        y=a*n+b
        if y<m:return ans
        n,b=divmod(y,m)
        a,m=m,a

def circle(arcs):
    pieces=[]
    for lo,hi in arcs:
        assert lo<=hi and hi-lo<M
        k=lo%M;w=hi-lo
        pieces.append((k,min(M-1,k+w)))
        if k+w>=M:pieces.append((0,k+w-M))
    merged=[]
    for lo,hi in sorted(pieces):
        if merged and lo<=merged[-1][1]+1:merged[-1][1]=max(hi,merged[-1][1])
        else:merged.append([lo,hi])
    return merged

def components(points):
    # A present child and its present supplying parent belong to the
    # same part of every partition into unions of complete source fibres.
    pools=[{p} for p in points]
    for p in points:
        for q in points:
            if (p+1)%q:continue
            v=next(s for s in pools if p in s);w=next(s for s in pools if q in s)
            if v is not w:v.update(w);pools.remove(w)
    return pools

def arcs_for(record, side):
    j=record['j']
    rlo,rhi=bounds(j)
    cap=(rhi if side==0 else 2/rlo)+Fraction(1,2**80)
    groups=components(record['must'][side])
    units=[prod(Fraction(q+1,q) for q in group) for group in groups]
    reserve=cap/prod(units)
    assert 1<=reserve<2
    spare=logband(reserve)[1]
    masses=[Fraction(1)]
    for g in units:masses += [x*g for x in masses]
    # Absorb every individual cyclotomic normalization correction in
    # log coordinates. 2^-80 is more than the proved 2^-1900 errors.
    pad=M>>80
    return [(logband(x)[0]-pad,logband(x)[1]+spare+pad) for x in masses],len(groups),reserve

def counter(arcs,sign,N):
    A,H=logband(Fraction(257,256))
    error=N*(H-A)
    assert error<M
    arcs=circle([(lo-error,hi+error) if sign==1 else (-hi-error,-lo+error) for lo,hi in arcs])
    def count(n):
        # Shift by A to count i from 1 rather than zero. Difference of the
        # floor sums counts exactly the residues within an inclusive arc.
        return sum(floors(n,M,A,A+M-lo)-floors(n,M,A,A+M-hi-1) for lo,hi in arcs)
    return count

def first(arcs,sign,limit,skip):
    count=counter(arcs,sign,limit)
    def valid(n):return count(n)-sum(count(j)-count(j-1) for j in skip if j<=n)
    if not valid(limit):return None
    l,h=1,limit
    while l<h:
        mid=(l+h)//2
        if valid(mid):h=mid
        else:l=mid+1
    return l

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--index',type=int,default=7478857)
    p.add_argument('--side',type=int,default=0,choices=(0,1))
    p.add_argument('--limit',type=int,default=10**12)
    a=p.parse_args()
    record=next(d for d in json.loads(Path(__file__).with_name('common-charge-leaf-witnesses.json').read_text()) if d['j']==a.index)
    arcs,g,cap=arcs_for(record,a.side)
    print('enclosing',len(arcs),'subproducts from',g,'groups',flush=True)
    for sign in (-1,1):
        ownsign=1 if a.side==0 else -1
        skip=[a.index] if sign==ownsign else []
        near=first(arcs,sign,a.limit,skip)
        print('sign',sign,'first candidate',near,'up to',a.limit,'omitting',skip,flush=True)
