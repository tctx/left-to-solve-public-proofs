"""Audit the two outer censuses and both source bounds, using checked Lucas certificates."""
from pathlib import Path
from math import gcd, prod, isqrt
from fractions import Fraction
from functools import cache
from subprocess import check_output

T = 10**16
binary_floor = 10**15
base_dir = Path(__file__).resolve().parent
factorizations = {}
def prefetch(numbers):
    numbers = set(numbers) - factorizations.keys()
    if not numbers:
        return
    lines = check_output(['factor'], input='\n'.join(map(str,numbers))+'\n', text=True)
    for line in lines.splitlines():
        k,f=line.split(':'); k=int(k); f=tuple(map(int,f.split()))
        assert prod(f)==k and all(x>=2 for x in f)
        factorizations[k]=f
def factors(k):
    if k not in factorizations:prefetch([k])
    return factorizations[k]
@cache
def prime(q):
    if q < 1000:return q>1 and all(q%r for r in range(2,isqrt(q)+1))
    fs=set(factors(q-1))
    assert all(prime(r) for r in fs)
    return any(pow(a,q-1,q)==1 and all(gcd(pow(a,(q-1)//r,q)-1,q)==1 for r in fs) for a in range(2,128))
def order(b,q):
    assert prime(q) and q!=b
    d=q-1
    for p in set(factors(d)):
        while d%p==0 and pow(b,d//p,q)==1:d//=p
    assert pow(b,d,q)==1 and all(pow(b,d//p,q)!=1 for p in set(factors(d)) if d%p==0)
    return d
def mass(p):return Fraction(p+1,p)
def omitted_is_composite(p):
    return any(p!=a and (p%a==0 or pow(a,p-1,p)!=1) for a in (2,3,5,7,11,13,17,19,23,29,31,37))
def run(anchor):
    labels=tuple(map(int,(base_dir/f'split{anchor}-1e16.txt').read_text().split()))
    L=set(labels)
    assert list(labels)==sorted(L) and all(2<x<=T for x in L)
    prefetch([x+d for x in L for d in [-1,1]])
    prefetch(r-1 for x in list(factorizations.values()) for r in x if r>=1000)
    assert all(prime(q) for q in L),[q for q in L if not prime(q)][:16]
    children={};closure={}
    core={3,5,7,19,31,223,607,anchor}
    for p in labels:
        fs=tuple(q for q in factors(p+1) if q not in (2,257))
        assert all(prime(q) and q in closure for q in fs) and len(set(fs))==len(fs)
        children[p]=fs
        closure[p]=frozenset({p}).union(*(closure[q] for q in fs))
    owned={q for p in core for q in children[p]}
    free=sorted(L-owned)
    smooth=sorted(2**b*257**c for b in range(1,T.bit_length()+1) for c in range(7) if 2**b*257**c<=T+1)
    assert 2*257**7>T+1
    inspected=0
    def test(start,m,chosen):
        nonlocal inspected
        f=core.union(*(closure[q] for q in chosen))
        used=[q for p in f for q in children[p]]+list(chosen)
        if len(used)!=len(set(used)):return
        v=prod(map(mass,f))
        if v>=2:return
        for h in smooth:
            p=h*m-1
            if p>T:break
            if p<=2 or p in L or p in (257,1783):continue
            inspected+=1
            if p%3!=1 or v*(p+1)>=2*p:continue
            assert omitted_is_composite(p),(p,anchor)
        for j in range(start,len(free)):
            q=free[j]
            if 2*m*q>T+1:break
            test(j+1,m*q,chosen+(q,))
    test(0,1,())
    roots=[(q,order(257,q)) for q in L if q%6144==1]
    roots=[(q,d) for q,d in roots if d%2048==0]
    todo=dict(roots)
    for r in range(2049,50_000_001,2048):
        if not todo:break
        if r in L or pow(257,r-1,r)!=1 or not prime(r):continue
        v=order(257,r)
        todo={q:d for q,d in todo.items() if d%v or (d//v)%2==0}
    assert not todo,todo
    tests=0
    for q in L:
        if q>binary_floor or q%16!=1:continue
        d=order(2,q)
        if d%32!=16:continue
        tests+=1
        if any((d//16)%l==0 for l in (3,5,7,13,29,53,173,1193)):continue
        # A divisor of the 23-index binary cyclotomic value.
        r=43717618369
        assert (d//16)%23==0 and prime(r) and r not in L and pow(256,23,r)==r-1
    print(anchor,len(L),inspected,len(roots),tests,flush=True)
for anchor in (3967,4111):run(anchor)
