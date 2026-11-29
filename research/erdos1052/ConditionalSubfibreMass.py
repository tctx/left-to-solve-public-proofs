"""Test two disjoint parts of one known outer fibre, using its finite possible-label list."""
from fractions import Fraction as F
from math import prod
from functools import cache
from pathlib import Path
import json
from DisjointChargeGap import components
from FixedPointRotation import bounds

root=Path(__file__).resolve().parent
EPS=F(1,2**80)

def load_record(j,cutoff=10**22):
    data=json.loads((root/'disjoint-outer-certificates.json').read_text())
    matches=[d for d in data if d['j']==j and d['cutoff']==cutoff]
    assert len(matches)==1
    return matches[0]

def test(record,j,sign=-1,T=10**22):
    assert T<=record['cutoff']
    labels=[p for p in record['may'][0] if p<=T]
    must=[p for p in record['must'][0] if p<=T]
    groups=components(must)
    units=[prod(F(p+1,p) for p in g) for g in groups]
    whole=prod(units)
    u0,u1=bounds(record['j']);u0-=EPS;u1+=EPS
    assert 1<u0<=u1<2
    # A retained path crossing the cutoff has one distinct last small
    # vertex. Its entire large prefix is bounded by (T+1)/(T-1).
    # All paths entirely above T have smooth terminals; use the public
    # dyadic-geometric large-terminal tail. (1+x)^n <= 1/(1-n*x).
    h=0
    while 2*257**h<=T+1:h+=1
    tail=F(T-1,T-1-2*len(labels))*F(T-1,T-1-4*h-5)
    opts=[p for p in labels if p not in must]
    weights=[F(p+1,p) for p in opts]
    suffix=[tail]*(len(weights)+1)
    for i in reversed(range(len(weights))):suffix[i]=suffix[i+1]*weights[i]
    M=1<<144
    def down(x):return x.numerator*M//x.denominator
    def up(x):return -(-x.numerator*M//x.denominator)
    factors=[(down(w),up(w)) for w in weights]
    remaining=[up(s) for s in suffix]
    def advance(a,b):return (a[0]*b[0]//M,-(-a[1]*b[1]//M))
    def viable(a,b,cap):
        return a[0]<=b[1] and a[1]*cap>=b[0]*M
    def box(l,h):return (down(l),up(h))
    U=box(u0,u1);r,s=bounds(j)
    if sign==-1:r,s=1/s,1/r
    seen=0
    for power in (F(1,2),F(1),F(2),F(4)):
        ml=r*power*(1-EPS);mh=s*power*(1+EPS)
        if mh<1 or ml>u1:continue
        B=box(ml,mh);C=box(u0/mh,u1/ml)
        def branch(k,b,c,u):
            nonlocal seen
            seen+=1
            if not (viable(b,B,remaining[k]) and viable(c,C,remaining[k]) and viable(u,U,remaining[k])):return False
            if k==len(weights):return True
            w=factors[k]
            included=advance(u,w)
            return branch(k+1,b,c,u) or branch(k+1,advance(b,w),c,included) or branch(k+1,b,advance(c,w),included)
        for mask in range(1<<len(units)):
            mb=prod((v for i,v in enumerate(units) if mask>>i&1),start=F(1));mc=whole/mb
            if mb>mh or mc>u1/ml:continue
            if branch(0,box(mb,mb),box(mc,mc),box(whole,whole)):return True,seen
    return False,seen

if __name__=='__main__':
    import sys
    D=int(sys.argv[1])
    record=load_record(D)
    for j in map(int,sys.argv[2:]):
        print(D,j,test(record,j),flush=True)
