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

    def solve(raw,top,maxdepth):
        # R is in [raw,raw+1]/SCALE and the fibre/complement ratios differ
        # from R and 2/R by strictly less than PAD/SCALE.
        assert SCALE<=raw<top<=2*SCALE
        lows=(raw-PAD,2*SCALE*SCALE//top-PAD)
        highs=(top+PAD,ceil(2*SCALE*SCALE,raw)+PAD)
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

if __name__=="__main__":
    import json
    parser=argparse.ArgumentParser()
    parser.add_argument("case",choices=CASES)
    parser.add_argument("--bits",type=int,default=26)
    opts=parser.parse_args()
    bits=0
    live=[0]
    for stop,T,d in [(10,10**8,20),(16,10**9,24),(22,10**10,35),(28,10**11,44),(34,10**13,60),(38,10**16,80)]:
        solve=prepare(opts.case,T)
        for b in range(bits+1,min(stop,opts.bits)+1):
            step=SCALE>>b
            fresh=[]; nodes=0
            for k in live:
                for j in (2*k,2*k+1):
                    a=SCALE+j*step
                    closed,n=solve(a,a+step,d);nodes+=n
                    if not closed:fresh.append(j)
            live=fresh;bits=b
            print(opts.case,"bits",b,"cells",len(live),"length",len(live)/(1<<b),"nodes",nodes,flush=True)
            path=HERE/f"joint-continuum-{opts.case}-{b}.json"
            path.write_text(json.dumps(dict(bits=b,indices=live,limit=T,depth=d)))
            if not live:break
        if bits==opts.bits or not live:break
