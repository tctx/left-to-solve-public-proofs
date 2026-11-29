"""Audit binary-source orders on the previously certified 2156-label outer set."""
from math import isqrt
from pathlib import Path
T=10**14
sieve=bytearray([1])*(isqrt(T)+1)
sieve[:2]=bytes(2)
for p in range(2,isqrt(len(sieve))+1):
    if sieve[p]:sieve[p*p::p]=bytes(len(sieve[p*p::p]))
primes=[i for i in range(2,len(sieve)) if sieve[i]]
def factors(n):
    ds=[]
    for p in primes:
        if p*p>n:break
        if n%p==0:
            ds.append(p)
            while n%p==0:n//=p
    if n>1:ds.append(n)
    return ds
def order(q):
    d=q-1
    for p in factors(d):
        while d%p==0 and pow(2,d//p,q)==1:d//=p
    assert pow(2,d,q)==1 and all(pow(2,d//p,q)!=1 for p in factors(d))
    return d
labels=tuple(map(int,Path(__file__).with_name("anchored-root-labels-1e14.txt").read_text().split()))
obstructions=(3,5,7,13,29,53,173,1193)
count=0
for q in labels:
    if q%16!=1:continue
    d=order(q)
    if d%32!=16:continue
    factor=next((p for p in obstructions if (d//16)%p==0),None)
    assert factor is not None,(q,d)
    print(q,d,d//16,factor)
    count+=1
assert len(labels)==2156 and count==45
print('All 45 binary-source orders force a forbidden divisor of m.')
