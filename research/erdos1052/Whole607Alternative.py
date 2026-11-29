"""Exact unconditional local alternative on the 607-present, 1783-absent arm.
No floating point, pseudoprimality tests, or high-prime cutoff assumptions.
"""
from fractions import Fraction as Q
from math import isqrt,prod
T=2**20
CORE=frozenset((3,5,7,19,31,223,607))
FORBID=frozenset((13,37,61,127,151,257,1783,3967,4111))
def unit(p):return Q(p+1,p)
def ceiling(p):return Q(p+1,p-1)
K=prod(unit(p) for p in CORE)
def exact_children(p,fac):
    v=p+1;out=[]
    while v>1:
        q=fac[v];v//=q
        if q not in (2,257):out.append(q)
    return out
def census():
    fac=list(range(T+2))
    for p in range(2,isqrt(T+1)+1):
        if fac[p]==p:
            for y in range(p*p,T+2,p):
                if fac[y]==y:fac[y]=p
    kids={};closure={}
    corekids={p:exact_children(p,fac) for p in CORE}
    for p in range(3,T+1,2):
        if p in FORBID or fac[p]!=p:continue
        if p not in CORE and K*(p+1)>=2*p:continue
        ds=exact_children(p,fac)
        if len(ds)!=len(set(ds)) or not all(q in kids for q in ds):continue
        path=frozenset({p}).union(*(closure[q] for q in ds));full=path|CORE
        if prod(unit(v) for v in full)>=2:continue
        allkids=[r for v in full for r in (ds if v==p else corekids[v] if v in CORE else kids[v])]
        if len(allkids)!=len(set(allkids)):continue
        kids[p]=ds;closure[p]=path
    assert CORE<=kids.keys()
    return kids
def leaf_tail():
    # Full unknown smooth-leaf inverse sum. For each c with
    # 2*257^c<=T+1 the least allowed u=2^b257^c above T+1 is "first".
    h=1;inverse=Q()
    while 2*h<=T+1:
        first=2*h
        while first<=T+1:first*=2
        inverse+=Q(2,first);h*=257
    inverse+=Q(257,256*h)
    excess=Q(2*(T+1),T-1)*inverse
    assert excess<1
    return 1/(1-excess)
def bounds(kids):
    top={}
    for p in reversed(sorted(kids)):
        possible=[top[r] for r,ds in kids.items() if ds and min(ds)==p]
        top[p]=min(ceiling(p),unit(p)*max([ceiling(T)]+possible))
    upper=leaf_tail()*prod(top[p] for p,ds in kids.items() if not ds)
    states=[(frozenset(),frozenset(),Q(1))]
    for p,ds in kids.items():
        ds=set(ds)
        more=[(sel|{p},used|ds,m*unit(p)) for sel,used,m in states if ds<=sel and not ds&used and m*unit(p)<2]
        if p in CORE:states=more
        else:states+=more
    prefix_upper=Q(); extremal=()
    for selected,used,m in states:
        # An extension from p crosses T at a parent with shift a multiple of 2p.
        u=m*leaf_tail()
        for p in selected-used:
            nxt=2*p*(1+(T+1)//(2*p))-1
            u*=ceiling(nxt)
        if u>prefix_upper:prefix_upper=u;extremal=tuple(sorted(selected))
    return upper,prefix_upper,len(states),extremal
def main():
    kids=census();U,V,n,points=bounds(kids)
    actual_floor=Q(2**25,2**24+1)*Q(257**32,257**32+1)
    assert U<actual_floor and V<actual_floor and K*unit(3967)*unit(4111)>2
    print('candidate primes',list(kids))
    print('terminal labels',[p for p,ds in kids.items() if not ds])
    print('unknown-leaf tail',leaf_tail())
    print('least-child envelope',U)
    print('exact maximum of the fixed-prefix upper endpoints',V)
    print('prefix count and maximizing prefix',n,points)
    print('strict simpler upper',Q((V*10**9).__ceil__(),10**9))
    print('mass if both present',K*unit(3967)*unit(4111))
if __name__=='__main__':main()
