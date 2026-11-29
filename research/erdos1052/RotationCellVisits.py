"""List all possible integer visits of the irrational rotation to a certified union of cells."""
import argparse
from bisect import bisect_left
import json
from pathlib import Path

BITS=96
M=1<<BITS
PREC=1<<256

def log2_band(num,den):
    """Enclose the binary logarithm between two integers divided by 2^BITS."""
    assert den<=num<=2*den
    if num==2*den:return M,M
    lo=num*PREC//den
    hi=(num*PREC+den-1)//den
    prefix=0
    for count in range(BITS):
        low=lo*lo//PREC
        high=(hi*hi+PREC-1)//PREC
        if low<2*PREC<=high:
            more=BITS-count
            return prefix<<more,(prefix+1)<<more
        bit=int(low>=2*PREC)
        if bit:low//=2;high=(high+1)//2
        prefix=2*prefix+bit
        lo,hi=low,high
    return prefix,prefix+1

def unite(bands):
    result=[]
    for lo,hi in sorted(bands):
        if result and lo<=result[-1][1]:
            result[-1][1]=max(result[-1][1],hi)
        else:result.append([lo,hi])
    return result

def visit_ids(bits,cells,first,last,baby):
    assert 1<=first<=last
    n=1<<bits
    # Include dyadic endpoint cells for the possible normalization wrap.
    runs=unite((k,k+1) for k in set(cells)|{0,n-1})
    A,H=log2_band(257,256)
    error=last*(H-A)
    assert error<M
    circular=[]
    for left,right in runs:
        lo=log2_band(n+left,n)[0]-error
        hi=log2_band(n+right,n)[1]+1
        if lo<0:circular.append((max(0,M+lo),M));lo=0
        circular.append((lo,min(hi,M)))
    arcs=unite(circular)
    # Every possible j lies where (A*j mod M) is in at least one arc.
    # Each block is a translated copy of the sorted baby residues.
    rows=sorted((A*i%M,i) for i in range(baby))
    keys=[a for a,i in rows]
    def hits(l,h):
        for k in range(bisect_left(keys,l),bisect_left(keys,h)):yield rows[k][1]
    for start in range(first,last+1,baby):
        shift=(A*start)%M
        group=set()
        for l,r in arcs:
            left=(l-shift)%M
            right=left+(r-l)
            group.update(hits(left,min(right,M)))
            if right>M:group.update(hits(0,right-M))
        for i in sorted(group):
            if start+i<=last:yield start+i

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("cover")
    p.add_argument("--lo",type=int,required=True)
    p.add_argument("--hi",type=int,required=True)
    p.add_argument("--output",required=True)
    p.add_argument("--block",type=int,default=32768)
    opts=p.parse_args()
    d=json.loads(Path(opts.cover).read_text())
    xs=list(visit_ids(d["bits"],d["indices"],opts.lo,opts.hi,opts.block))
    Path(opts.output).write_text(json.dumps(xs))
    print(f"{len(xs)} candidate visits in [{opts.lo}, {opts.hi}]")
