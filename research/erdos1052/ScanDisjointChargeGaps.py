"""List all possible rotation visits before checking their conditional Euler masses."""
from fractions import Fraction
from pathlib import Path
from DisjointChargeGap import M,logband,circle,floors,arcs_for
from ConditionalSubfibreMass import test,load_record
import argparse,json
root=Path(__file__).resolve().parent
def visits(arcs,sign,N):
    A,H=logband(Fraction(257,256));error=N*(H-A)
    bands=circle([(l-error,h+error) if sign==1 else (-h-error,-l+error) for l,h in arcs])
    for l,h in bands:
        def count(n):
            return floors(n,M,A,A+M-l)-floors(n,M,A,A+M-h-1)
        def search(lo,hi,cl,ch):
            if cl==ch:return
            if hi==lo+1:
                assert ch==cl+1
                yield hi;return
            mid=(lo+hi)//2;cm=count(mid)
            yield from search(lo,mid,cl,cm)
            yield from search(mid,hi,cm,ch)
        yield from search(0,N,0,count(N))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('index',type=int);p.add_argument('limit',type=int);p.add_argument('--sign',type=int,choices=(-1,1),default=-1)
    a=p.parse_args()
    data=load_record(a.index);arcs,_,_=arcs_for(data,0)
    ids=sorted(visits(arcs,a.sign,a.limit));assert len(ids)==len(set(ids))
    if a.sign==1 and a.index in ids:ids.remove(a.index)
    print('rotation hits',len(ids),'first',ids[:5],flush=True)
    pending=[];nodes=0
    for j in ids:
        ok,n=test(data,j,a.sign);nodes+=n
        if ok:pending.append(j);print('unclosed',j,flush=True)
    print('all',len(ids),'checked;',nodes,'nodes; remaining',pending,flush=True)
