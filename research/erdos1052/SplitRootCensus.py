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
ap.add_argument('--anchor',type=int,choices=(3967,4111),required=True)
args=ap.parse_args()
LIMIT=args.limit
CORE=frozenset({3,5,7,19,31,223,607,args.anchor})
@cache
def unit(p):
    return Fraction(p+1, p)

@cache
def ceiling(p):
    return Fraction(p+1, p-1)

@cache
def mass(points):
    return prod(unit(q) for q in points)

# The outer census only discards proven composites. Passing these filters is
# a necessary condition, sufficient for the induction even with false positives.
@cache
def prime(q):
    return q>=2 and all(q==p or q%p for p in (2,3,5,7,11,13,17,19,23,29,31,37)) and all(q==a or pow(a,q-1,q)==1 for a in (2,3,5,7,11))

children = {3: (), 5: (3,), 7: (), 19: (5,), 31: (), 223: (7,), 607: (19,)}
children[args.anchor]=(31,) if args.anchor==3967 else ()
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
    products = {1:[(1,())]}

    def emit(value, subset):
        for h in smooth:
            q = h*value-1
            if 477<=q<=LIMIT and q%3==1 and q not in CORE and q not in {257,1783} and prime(q):
                heappush(heap, (q,subset))

    def extend(p):
        bound=(LIMIT+1)//(2*p)
        more=[]
        for bits in range(1,bound.bit_length()+1):
            for x,subset in products.get(bits,()):
                if x<=bound:
                    y=x*p
                    entry=(y,subset+(p,))
                    more.append(entry)
                    emit(*entry)
        for entry in more:
            products.setdefault(entry[0].bit_length(),[]).append(entry)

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
labels=sorted(closures)
print('anchor',args.anchor,'limit',LIMIT,'count',len(labels),flush=True)
if args.labels:
    with open(args.labels,'w') as f:
        for q in labels:print(q,file=f)
