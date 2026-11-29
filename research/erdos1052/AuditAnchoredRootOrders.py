"""Replay the finite root exclusion by checking a smallest omitted label."""
from fractions import Fraction
from math import gcd,isqrt,prod
from functools import cache
from pathlib import Path
T=10**14
labels=tuple(map(int,(Path(__file__).parent/'anchored-root-labels-1e14.txt').read_text().split()))
assert tuple(sorted(set(labels)))==labels and len(labels)==2156
L=set(labels)
core={3,5,7,19,31,223,607}
banned={257,1783}
sieve=bytearray([1])*(isqrt(T)+1)
sieve[:2]=bytes(2)
for i in range(2,isqrt(len(sieve)-1)+1):
    if sieve[i]:sieve[i*i::i]=bytes(len(sieve[i*i::i]))
primes=[i for i in range(2,len(sieve)) if sieve[i]]
def fac(n):
    fs=[]
    for p in primes:
        if p*p>n:break
        while n%p==0:fs.append(p);n//=p
    if n>1:fs.append(n)
    return fs
@cache
def prime(p):
    if p<len(sieve):return bool(sieve[p])
    if p%2==0 or pow(2,p-1,p)!=1:return False
    return all(p%q for q in primes if q*q<=p)
children={};closure={}
for p in labels:
    assert prime(p)
    fs=tuple(r for r in fac(p+1) if r not in (2,257))
    assert len(fs)==len(set(fs)) and all(r in closure for r in fs)
    children[p]=fs
    closure[p]=frozenset([p]).union(*(closure[r] for r in fs))
core_taken={q for p in core for q in children[p]}
available=tuple(q for q in labels if q not in core_taken)
smooth=sorted(2**a*257**b for a in range(1,T.bit_length()+1) for b in range(7)
              if 2**a*257**b<=T+1)
assert 2*257**7>T+1
def unit(p):return Fraction(p+1,p)
inspected=0
def test(i,m,selected):
    global inspected
    forced=core.union(*(closure[q] for q in selected))
    used=[q for p in forced for q in children[p]]+list(selected)
    if len(used)!=len(set(used)):return
    mass=prod(unit(p) for p in forced)
    if mass>=2:return
    for h in smooth:
        p=h*m-1
        if p>T:break
        if p<=2 or p in L or p in banned:continue
        inspected+=1
        # A noncore ordinary p≡2 mod3 would duplicate the supplier 5.
        if p%3!=1 or mass*(p+1)>=2*p:continue
        assert not prime(p),(p,selected)
    for j in range(i,len(available)):
        q=available[j]
        if 2*m*q>T+1:break
        test(j+1,m*q,selected+(q,))
test(0,1,())
witnesses={2147205121:319489,4311201793:1130497,68987123713:18433,82103623681:319489,
4398689820673:114689,10098520104961:286721,17175703222273:817153,34351512778753:1130497,
35455458263041:9732097,40393929879553:1130497,70910916526081:147457}
def order(p):
    k=p-1
    for f in sorted(set(fac(k))):
        while k%f==0 and pow(257,k//f,p)==1:k//=f
    assert pow(257,k,p)==1 and all(pow(257,k//f,p)!=1 for f in set(fac(k)))
    return k
eligible={q for q in L if q%6144==1 and order(q)%2048==0}
assert eligible==witnesses.keys()
for q,r in witnesses.items():
    assert prime(r) and r not in L and r<=T
    a,b=order(q),order(r)
    assert a%b==0 and (a//b)%2==1
print('Verified',len(L),'outer labels;',inspected,'unlisted shifts considered;',
      len(eligible),'possible root orders all force an omitted prime.')
