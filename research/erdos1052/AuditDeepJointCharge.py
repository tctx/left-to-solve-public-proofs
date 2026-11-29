"""No interval reuse: audit joint prime-fibre mass exclusions by integer arithmetic."""
import argparse
from itertools import product
from pathlib import Path
from math import prod, isqrt

SCALE = 2**112
PAD = 2**32  # represents 2^-80
HERE = Path(__file__).resolve().parent
CASES = {
    '3967': ('split3967-1e16.txt',((3,5,19,607),(7,223),(31,3967))),
    '4111': ('split4111-1e16.txt',((3,5,19,607),(7,223),(31,),(4111,))),
    '1783': ('present1783-1e16.txt',((3,5,19),(7,223,1783),(31,991),(4111,))),
}

def ceil(a,b): return -(-a//b)
def up(x,y): return ceil(x*y,SCALE)
def indices(mask):
    while mask:
        a=mask&-mask; yield a.bit_length()-1; mask-=a

def prepare(case,T,labels=None,forcing=None,capture=None):
    fname,groups=CASES[case]
    primes=[int(s) for s in (HERE/fname).read_text().split() if int(s)<=T]
    if labels is not None:primes=sorted(labels)
    assert len(primes)==len(set(primes)) and primes==sorted(primes) and (labels is not None or T<=10**16)
    size=len(primes); universe=(1<<size)-1; byprime={p:i for i,p in enumerate(primes)}
    children=[]; supersets=[1<<i for i in range(size)]; consumers=[0]*size
    for i,p in enumerate(primes):
        z=p+1
        for s in (2,257):
            while z%s==0:z//=s
        ks=[]
        for j in range(i):
            if z==1:break
            if z%primes[j]==0:ks.append(j);z//=primes[j]
        assert z==1
        children.append(ks)
        for j in ks:consumers[j]|=1<<i
    for i in reversed(range(size)):
        for j in children[i]:supersets[j]|=supersets[i]
    clash=[]
    for i,ks in enumerate(children):
        gone=0
        for j in ks:
            for v in indices(consumers[j] & ~(1<<i)):gone|=supersets[v]
        clash.append(gone)
    unit=[ceil((p+1)*SCALE,p) for p in primes]
    bound=[ceil((p+1)*SCALE,p-1) for p in primes]
    outside=ceil((T+1)*SCALE,T-1)
    n=0
    while 2*257**n<=T+1:n+=1
    # Leaf q>T: B(q)-1=2/(q-1), sum <= (4n+5)/(T-1).
    tail=ceil((T-1)*SCALE,T-1-4*n-5)
    base=[]
    for assignment in product((0,1),repeat=len(groups)):
        must=[[],[]]
        for who, group in zip(assignment,groups):must[who].extend(byprime[p] for p in group)
        poss=[universe,universe]; chosen=[0,0]; lower=[SCALE,SCALE]
        for s in range(2):
            for v in must[s]:
                chosen[s]|=1<<v
                poss[1-s]&=~supersets[v]
                poss[0]&=~clash[v];poss[1]&=~clash[v]
                lower[s]=lower[s]*(primes[v]+1)//primes[v]
        if forcing:
            req,may,cut=forcing
            for w in (0,1):
                for q in req[w]:
                    v=byprime[q]
                    if chosen[1-w]&(1<<v):break
                    if not chosen[w]&(1<<v):
                        lower[w]=lower[w]*(q+1)//q
                        chosen[w]|=1<<v
                    poss[1-w]&=~supersets[v]
                    for u in (0,1):poss[u]&=~clash[v]
                for i,q in enumerate(primes):
                    if q<=cut and q not in may[w]:poss[w]&=~supersets[i]
        if any(c&~p for c,p in zip(chosen,poss)):continue
        base.append((poss,chosen,lower))

    def maxmass(poss,chosen):
        own={}
        for v in indices(chosen):
            for q in children[v]:own[q]=v
        peak={};res=tail; values={}
        for v in reversed(list(indices(poss))):
            if v in own:
                w=own[v]; cont=values[w] if children[w][0]==v else SCALE
            else:
                cont=max(outside,peak.get(v,SCALE))
            val=min(bound[v],up(unit[v],cont))
            values[v]=val
            if children[v]:
                k=children[v][0]
                if val>peak.get(k,0):peak[k]=val
            else:res=up(res,val)
        return res

    def solve(raw,maxdepth):
        # R is in [raw,raw+1]/SCALE and the fibre/complement ratios differ
        # from R and 2/R by strictly less than PAD/SCALE.
        assert raw>SCALE+PAD
        lows=(raw-PAD,2*SCALE*SCALE//(raw+1)-PAD)
        highs=(raw+1+PAD,ceil(2*SCALE*SCALE,raw)+PAD)
        counter=0
        todo=[(p.copy(),c.copy(),l.copy(),0) for p,c,l in base if all(x<y for x,y in zip(l,highs))]
        while todo:
            poss,chosen,lmass,depth=todo.pop();counter+=1
            if any(x>=y for x,y in zip(lmass,highs)):continue
            for s in (0,1):
                gap=highs[s]-lmass[s]
                cutoff=lmass[s]//gap
                if cutoff>=primes[0]:
                    for v in indices(poss[s]&~chosen[s]):
                        if primes[v]>cutoff:break
                        poss[s]&=~supersets[v]
            if any(c&~p for p,c in zip(poss,chosen)):continue
            if any(maxmass(poss[s],chosen[s])<lows[s] for s in (0,1)):continue
            unknown=(poss[0]|poss[1])&~(chosen[0]|chosen[1])
            if not unknown or depth>=maxdepth:
                if capture is None:return False,counter
                capture.append(([{primes[i] for i in indices(m)} for m in chosen],
                                [{primes[i] for i in indices(m)} for m in poss]))
                continue
            a=unknown&-unknown; v=a.bit_length()-1
            todo.append(([x&~supersets[v] for x in poss],chosen,lmass,depth+1))
            for s in (0,1):
                if not poss[s]&a:continue
                assert all(chosen[s]&(1<<q) for q in children[v])
                p=[x&~clash[v] for x in poss];p[1-s]&=~supersets[v]
                c=chosen.copy();c[s]|=a
                l=lmass.copy();l[s]=l[s]*(primes[v]+1)//primes[v]
                todo.append((p,c,l,depth+1))
        return not bool(capture),counter
    return solve

from functools import cache
import subprocess

@cache
def certified_prime(n):
    if n<200:return n>1 and all(n%d for d in range(2,isqrt(n)+1))
    if n%2==0 or any(pow(a,n-1,n)!=1 for a in (2,3,5)):return False
    factors=list(map(int,subprocess.check_output(['factor',str(n-1)],text=True).split(':')[1].split()))
    assert prod(factors)==n-1 and all(certified_prime(q) for q in factors)
    from math import gcd
    for a in range(2,100):
        if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(factors)):
            return True
    fs=list(map(int,subprocess.check_output(['factor',str(n)],text=True).split(':')[1].split()))
    if len(fs)>1 and prod(fs)==n and all(1<d<n for d in fs):return False
    return all(n%d for d in range(2,isqrt(n)+1))

def enlarged(may,cut,limit):
    # Each label above cut has at most one child above cut as 2*cut^2>limit.
    assert 2*cut*cut>limit
    products=[1]
    for q in sorted(may):
        products += [p*q for p in products if 2*p*q<=limit+1]
    smooth=[]
    a=2
    while a<=limit+1:
        b=a
        while b<=limit+1:smooth.append(b);b*=2
        a*=257
    multipliers=sorted({a*p for a in smooth for p in products if a*p<=limit+1})
    high={a-1 for a in multipliers if cut<a-1<=limit and certified_prime(a-1)}
    frontier=high.copy()
    while frontier:
        more=set()
        for q in frontier:
            for a in multipliers:
                z=q*a-1
                if z>limit:break
                if certified_prime(z):more.add(z)
        frontier=more-high
        high|=frontier
    return may|high

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--j',type=int,default=52670)
    ap.add_argument('--case',choices=CASES,default='4111')
    ap.add_argument('--cut',type=int,default=10**13)
    ap.add_argument('--limit',type=int,default=10**17)
    args=ap.parse_args()
    z=257**args.j
    raw=(z*SCALE)>>(z.bit_length()-1)
    cap=[]
    solve=prepare(args.case,args.cut,capture=cap)
    answer,n=solve(raw,52)
    print('Small cutoff',args.cut,'nodes',n,'remaining states',len(cap),flush=True)
    if cap:
        must=[set.intersection(*(c[0][s] for c in cap)) for s in (0,1)]
        may=[set.union(*(c[1][s] for c in cap)) for s in (0,1)]
        print('Guaranteed labels',list(map(len,must)),'permitted small labels',list(map(len,may)),flush=True)
        labels= set.union(*(enlarged(m,args.cut,args.limit) for m in may))
        print('Conditional ordinary outer size',len(labels),'through',args.limit,flush=True)
        solve=prepare(args.case,args.limit,labels,(must,may,args.cut))
        answer,n=solve(raw,100)
        print('Deep nodes',n,'excluded',answer)
        assert answer
