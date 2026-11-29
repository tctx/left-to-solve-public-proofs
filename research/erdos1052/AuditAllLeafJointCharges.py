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

def prepare(case,T):
    fname,groups=CASES[case]
    primes=[int(s) for s in (HERE/fname).read_text().split() if int(s)<=T]
    assert len(primes)==len(set(primes)) and primes==sorted(primes) and T<=10**16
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
        assert all((c&~p)==0 for c,p in zip(chosen,poss))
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
            if not unknown or depth>=maxdepth:return False,counter
            a=unknown&-unknown; v=a.bit_length()-1
            todo.append(([x&~supersets[v] for x in poss],chosen,lmass,depth+1))
            for s in (0,1):
                if not poss[s]&a:continue
                assert all(chosen[s]&(1<<q) for q in children[v])
                p=[x&~clash[v] for x in poss];p[1-s]&=~supersets[v]
                c=chosen.copy();c[s]|=a
                l=lmass.copy();l[s]=l[s]*(primes[v]+1)//primes[v]
                todo.append((p,c,l,depth+1))
        return True,counter
    return solve

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--hi',type=int,default=8193)
    ap.add_argument('--case',choices=CASES)
    args=ap.parse_args()
    # Exact normalized mantissas computed without recurrence rounding.
    z=1;targets={}
    for j in range(1,args.hi+1):
        z*=257
        targets[j]=(z*SCALE)>>(z.bit_length()-1)
    for case in ([args.case] if args.case else CASES):
        remaining=list(targets)
        for limit,depth in [(10**8,24),(10**11,44),(10**13,70),(10**16,90)]:
            solve=prepare(case,limit); visited=0; new=[]
            for j in remaining:
                ok,n=solve(targets[j],depth);visited+=n
                if not ok:new.append(j)
            remaining=new
            print(case,'limit',limit,'nodes',visited,'remaining count',len(remaining),
                  'first',remaining[:24],flush=True)
            if not remaining:break
        print(case,'residual:',remaining,flush=True)

if __name__=='__main__': main()
