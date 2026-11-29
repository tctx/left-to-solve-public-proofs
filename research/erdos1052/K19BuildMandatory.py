"""Build leaf tests and exact block outputs for the 1783-arm mandatory screen."""
from fractions import Fraction
from itertools import product
from math import prod
import hashlib
import json
from pathlib import Path
here = Path(__file__).resolve().parent
S = 1 << 64
W = 2_000_000
radius=Fraction(1,2**36)
groups=[[3,5,19],[7,223,1783],[31,991],[4111]]
factors=[prod(Fraction(p+1,p) for p in g) for g in groups]
bounds=[]
for mask in product((0,1),repeat=4):
    a=prod(v for b,v in zip(mask,factors) if b)
    b=prod(v for g,v in zip(mask,factors) if not g)
    low=(a-radius)*S-W
    high=2*S/(b-radius)
    bounds.append((low.numerator//low.denominator,high.numerator//high.denominator+1))
intervals=[]
for a,b in sorted(bounds):
    if intervals and a <=intervals[-1][1]:
        intervals[-1]=(intervals[-1][0],max(b,intervals[-1][1]))
    else:intervals.append((a,b))
def kept(lo):return any(a<=lo<=b for a,b in intervals)
def classify(lo,lim):
    if len(lim)==1:
        a,b=lim[0]; return f'decide ({a} ≤ {lo} ∧ {lo} ≤ {b})'
    half=len(lim)//2
    return f'if {lo} ≤ {lim[half-1][1]} then {classify(lo,lim[:half])} else {classify(lo,lim[half:])}'
def build():
    lo=hi=S
    blocks=[]
    for block in range(512):
        before=(lo,hi); hits=[]
        for d in range(block*1024+1,block*1024+1025):
            k=9 if lo*257>=S*512 else 8
            lo,hi=lo*257//2**k,hi*257//2**k+1
            assert S+1<=lo<=hi<2*S and hi-lo<=W
            if kept(lo):hits.append(d)
        blocks.append((before,(lo,hi),hits))
    survivors = [i for _, _, ds in blocks for i in ds]
    assert len(survivors) == 3185
    digest = hashlib.sha256(','.join(map(str,survivors)).encode()).hexdigest()
    assert digest == 'a9f996bdf4af770fc8091c3f11b23f3ab77be5dd04495c4f813686dd8776bfda'
    prior = here/'k19-1783-relaxed-screen.json'
    if prior.exists():
        assert survivors == json.loads(prior.read_text())['mandatory']
    return blocks
if __name__=='__main__':
    blocks=build();print(len(intervals),sum(len(t) for _,_,t in blocks));print(classify('n',intervals))

def emit_data():
    blocks=build()
    def state(v):return f'⟨{v[0]},{v[1]}⟩'
    def subtree(i,n):
        if n==1:return f'(.leaf {blocks[i][2]})'
        h=n//2
        return f'(.node {state(blocks[i+h][0])} {subtree(i,h)} {subtree(i+h,h)})'
    with (here/'K19MandatoryData.lean').open('w') as f:
        def emit(s):print(s,file=f)
        emit('import K19MandatoryTree\nnamespace K19Mandatory')
        count=16
        for i in range(0,512,count):
            nm=f'part{i//count}'
            emit(f'def {nm} : Tree := {subtree(i,count)}')
            emit(f'set_option maxRecDepth 30000 in\nset_option maxHeartbeats 0 in\ntheorem {nm}_ok : Tree.valid 4 {nm} {1024*i} {state(blocks[i][0])} {state(blocks[i+count-1][1])}=true := by decide +kernel')
        def combined(i,n):
            if n==count:return f'part{i//count}',f'part{i//count}_ok'
            h=n//2
            l,lc=combined(i,h); r,rc=combined(i+h,h)
            return f'(.node {state(blocks[i+h][0])} {l} {r})',f'(Bool.and_eq_true_iff.mpr ⟨{lc},{rc}⟩)'
        t,proof=combined(0,512)
        emit(f'def full : Tree := {t}')
        emit(f'theorem full_ok : Tree.valid 9 full 0 {state(blocks[0][0])} {state(blocks[-1][1])}=true :=\n  {proof}')
        emit('def candidates : List Nat := full.hits\ntheorem candidates_size : candidates.length=3185 := by decide +kernel')
        emit(f'theorem output {{d : Nat}} (pos : 0<d) (hi : d≤524288) : let v := iter d {state(blocks[0][0])}; regular v=true ∧ (accept v.lo=true → d∈candidates) := by\n  simpa [candidates] using (Tree.valid_sound full_ok).2 d pos hi')
        emit('#print axioms output\n#print axioms candidates_size\nend K19Mandatory')
if __name__=='__main__':emit_data()
