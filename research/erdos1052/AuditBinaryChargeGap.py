"""Replay the positive-charge complement test using exact rational suffix products."""
from fractions import Fraction as F
from itertools import product
from math import prod
from ConditionalSubfibreMass import load_record, EPS
from DisjointChargeGap import arcs_for, components
from FixedPointRotation import bounds
from ScanDisjointChargeGaps import visits

def survives(record, index):
    cutoff=record['cutoff']
    mandatory=set(record['must'][1])
    possible=set(record['may'][1])
    assert mandatory <= possible and all(q<=cutoff for q in possible)
    groups=components(sorted(mandatory))
    forced=[prod(F(p+1,p) for p in g) for g in groups]
    extras=[F(p+1,p) for p in sorted(possible-mandatory)]
    L=len(possible)
    h=0
    while 2*257**h<=cutoff+1: h+=1
    roof=F(cutoff-1,cutoff-1-2*L)*F(cutoff-1,cutoff-6-4*h)
    roofs=[roof]
    for w in reversed(extras): roofs.append(w*roofs[-1])
    roofs.reverse()
    lo,hi=bounds(record['j'])
    total=(2/hi-EPS,2/lo+EPS)
    lower,upper=bounds(index)
    def touches(value, target, room):
        return value<=target[1] and value*room>=target[0]
    for scale in (F(1,2),F(1),F(2),F(4)):
        target=(scale*lower*(1-EPS),scale*upper*(1+EPS))
        if target[1]<1 or target[0]>total[1]: continue
        other=(total[0]/target[1],total[1]/target[0])
        def extend(i,b,c):
            cap=roofs[i]
            if not all((touches(b,target,cap),touches(c,other,cap),touches(b*c,total,cap))): return False
            if i==len(extras): return True
            w=extras[i]
            return extend(i+1,b,c) or extend(i+1,b*w,c) or extend(i+1,b,c*w)
        for mask in product((False,True),repeat=len(forced)):
            b=prod((v for v,flag in zip(forced,mask) if flag),start=F(1))
            c=prod(forced)/b
            if extend(0,b,c): return True
    return False

if __name__=='__main__':
    for first,expected in ((7478857,0),(9829987,0),(12604388,0),(15514124,44)):
        record=load_record(first)
        arcs,_,_=arcs_for(record,1)
        hits=list(visits(arcs,1,10**9))
        assert len(hits)==len(set(hits))==expected
        for j in hits: assert not survives(record,j),(first,j)
        print(first,len(hits),'rotation visits; all excluded',flush=True)
