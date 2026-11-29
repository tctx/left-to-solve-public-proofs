"""Enumerate locally possible ordinary primes and test repeated-source orders
on the 223- and 607-present, 1783-absent branch. Use 100000000000000 for
the audited cutoff and --labels PATH to export the finite outer census.
The increasing closure enumeration is adapted from NearTwoGlobal607.py.
"""
from bisect import bisect_right
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from math import gcd, isqrt, prod

import argparse
ap=argparse.ArgumentParser()
ap.add_argument('limit',nargs='?',type=int,default=10**12)
ap.add_argument('--labels')
args=ap.parse_args()
LIMIT=args.limit
CORE=frozenset({3,5,7,19,31,223,607})
@cache
def unit(p):
    return Fraction(p+1, p)

@cache
def ceiling(p):
    return Fraction(p+1, p-1)

@cache
def mass(points):
    return prod(unit(q) for q in points)

# All possible trial divisors for every number tested below.
bound = isqrt(LIMIT)
sieve = bytearray([1]) * (bound+1)
for i in range(2, isqrt(bound)+1):
    if sieve[i]:
        sieve[i*i::i] = bytes(len(sieve[i*i::i]))
small_primes = [i for i in range(2, bound+1) if sieve[i]]

@cache
def prime(q):
    # Fermat failures certify composites. Since all final acceptances are
    # exact, this filter does not depend on probable-prime assumptions.
    if q<2 or (q>2 and q%2==0):
        return False
    if q in (2,3):
        return True
    if pow(2,q-1,q)!=1 or (q%3 and pow(3,q-1,q)!=1):
        return False
    # Factor q-1 by trial division and use the Lucas primality criterion:
    # a witness with multiplicative order q-1 proves q prime.
    m=q-1
    prime_factors=[]
    for r in small_primes:
        if r*r>m:break
        if m%r==0:
            prime_factors.append(r)
            while m%r==0:m//=r
    if m>1:prime_factors.append(m)
    for a in range(2,min(q,36)):
        if pow(a,q-1,q)==1 and all(gcd(pow(a,(q-1)//r,q)-1,q)==1 for r in prime_factors):
            return True
    return all(q%r for r in small_primes[:bisect_right(small_primes,isqrt(q))])


children = {3: (), 5: (3,), 7: (), 19: (5,), 31: (), 223: (7,), 607: (19,)}
closures = {}
for q in sorted(CORE):
    closures[q] = frozenset({q}).union(*(closures[r] for r in children[q]))

@cache
def consistent(points):
    consumers = [r for q in points for r in children[q]]
    return len(set(consumers)) == len(consumers) and mass(points) < 2

def candidates():
    # Enumerate p+1 = h times a squarefree product of available odd simple
    # primes. Each such child is less than p. The heap processes p in order.
    smooth = []
    core_power=1
    while 2*core_power<=LIMIT+1:
        coefficient=2*core_power
        while coefficient<=LIMIT+1:
            smooth.append(coefficient)
            coefficient*=2
        core_power*=257
    heap = []
    products = [(1, ())]

    def emit(value, subset):
        for h in smooth:
            q = h*value-1
            if 477<=q<=LIMIT and q%3==1 and q not in CORE and q not in {257,1783} and prime(q):
                heappush(heap, (q,subset))

    def extend(p):
        more = []
        for x, subset in products:
            y = x*p
            if 2*y<=LIMIT+1:
                entry = (y,subset+(p,))
                more.append(entry)
                emit(*entry)
        products.extend(more)

    emit(1, ())
    consumed = {r for p in CORE for r in children[p]}
    for p in sorted(CORE - consumed):
        extend(p)
    while heap:
        p, subset = heappop(heap)
        assert p not in closures
        children[p] = subset
        close = frozenset({p}).union(*(closures[r] for r in subset))
        if consistent(CORE|close):
            closures[p] = close
            if 2*p<=LIMIT+1:
                extend(p)

candidates()
primes=sorted(closures)
if args.labels:
    with open(args.labels,"w") as out:
        out.writelines(f"{p}\n" for p in primes)


def multiplicative_order(base,q):
    order=q-1
    rem=order
    for f in small_primes:
        if f*f>rem:break
        if rem%f:continue
        while rem%f==0:rem//=f
        while order%f==0 and pow(base,order//f,q)==1:order//=f
    if rem>1:
        while order%rem==0 and pow(base,order//rem,q)==1:order//=rem
    assert pow(base,order,q)==1
    return order

def split(n):
    part=n & -n
    return part,n//part

# Multiple orders contribute a compulsory repeated-source prime. If q is
# a root then e is an odd multiple of ord_q(257)/2. Thus any small r with
# equal 2-adic order and dividing odd part is a root as well.
bad={}
for r in range(2049, min(LIMIT,50000000)+1,2048):
    if r in closures or not prime(r):continue
    order=multiplicative_order(257,r)
    twopart,oddpart=split(order)
    if twopart>=2048:
        bad.setdefault(twopart,{}).setdefault(oddpart,r)
print("cutoff",LIMIT,"local labels",len(primes),flush=True)
survived=[]
for q in primes:
    if q%6144!=1:continue
    order=multiplicative_order(257,q)
    high,odd=split(order)
    if high<2048:continue
    w=next((r for d,r in bad.get(high,{}).items() if odd%d==0),None)
    if w is None:survived.append(q)
    print("root",q,"order",order,"forced excluded witness",w)
print("survive",survived,flush=True)
