"""Bound the density of a normalized charge repeated in disjoint fibres."""
import argparse
import json
from pathlib import Path
from RotationCellVisits import M,log2_band,unite

def intersection(a,b):
    i=j=0
    result=[]
    while i<len(a) and j<len(b):
        left=max(a[i][0],b[j][0])
        right=min(a[i][1],b[j][1])
        if left<=right:
            result.append((left,right))
        if a[i][1]<=b[j][1]:i+=1
        else:j+=1
    return unite(result)

def charges(arm,bits,copies):
    n=1<<bits
    data=json.loads(Path(__file__).with_name(f'joint-continuum-{arm}-{bits}.json').read_text())
    assert data['bits']==bits
    cells=unite((k,k+1) for k in {*data['indices'],0,n-1})
    allowed=unite((log2_band(n+l,n)[0],log2_band(n+r,n)[1]) for l,r in cells)
    admissible=allowed
    for count in range(2,copies+1):
        lifts=unite(((turn*M+l)//count,(turn*M+r+count-1)//count)
                    for turn in range(count) for l,r in allowed)
        admissible=intersection(admissible,lifts)
    return admissible

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--bits',type=int,default=16)
    ap.add_argument('--copies',type=int,default=8)
    opts=ap.parse_args()
    for h in range(1,opts.copies+1):
        arcs=unite(arc for arm in ('3967','4111','1783') for arc in charges(arm,opts.bits,h))
        measure=sum(r-l for l,r in arcs)
        print(h,len(arcs),(measure*10**9+M-1)//M,'per billion',flush=True)
