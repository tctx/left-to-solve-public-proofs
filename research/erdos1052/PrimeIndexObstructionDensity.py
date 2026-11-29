"""Rigorous Chinese-remainder count for forced composite quotients."""
from collections import defaultdict
from fractions import Fraction
from math import gcd
from PrimeShiftModularWitnesses import witnesses,factors
import argparse

def count(cap,max_order):
    base=510510
    rows=witnesses(cap,max_order)
    excluded=set()
    groups=defaultdict(lambda:defaultdict(set))
    for d,r,q,path in rows:
        h=gcd(base,d)
        p=d//h
        if p==1:
            excluded.update(range(r,base,d))
        elif gcd(p,base)==1 and factors(p)==[p]:
            groups[p][(h,r%h)].add(r%p)
    # The group for each new p removes a set of residues depending solely
    # on the base coordinate. Use an upward fixed-point enclosure at each
    # multiplication. All p are distinct and coprime to the base.
    scale=10**15
    plain=Fraction(1)
    conditional=[]
    for p,blocks in groups.items():
        always=set()
        for (h,r),values in blocks.items():
            if h in (1,2):always.update(values)
        events=[(h,r,a-always) for (h,r),a in blocks.items() if h>2 and a-always]
        if not events:plain*=Fraction(p-1-len(always),p-1)
        else:conditional.append((p,len(always),events))
    start=(plain.numerator*scale+plain.denominator-1)//plain.denominator
    weights=[start if gcd(b,base)==1 and b not in excluded else 0 for b in range(base)]
    tot=sum(gcd(b,base)==1 for b in range(base))
    for p,fixed,events in conditional:
        extra=defaultdict(set)
        for h,r,values in events:
            for b in range(r,base,h):
                if weights[b]:extra[b].update(values)
        keep=p-1-fixed
        weights=[(w*(keep-len(extra.get(b,())))+p-2)//(p-1) if w else 0 for b,w in enumerate(weights)]
    residual=(sum(weights)*10**9+tot*scale-1)//(tot*scale)
    print('base',base,'units',tot,'witnesses',len(rows),'auxiliary primes',len(groups),
          'at most',residual,'per billion survive',flush=True)
    return residual

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=100000)
    p.add_argument('--order',type=int,default=10000)
    args=p.parse_args()
    count(args.limit,args.order)
