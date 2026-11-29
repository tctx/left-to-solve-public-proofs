"""Conditional exclusion of allocation 186 on the repeat-257, 607-present branch.

Requires the two source components and their exact ratios. A simple prime and
every odd prime other than 257 dividing its shift p+1 lie on the same side.
A simple prime can occur in all shifts together at most once, with multiplicity.
This certificate uses trial division, finite enumeration and exact rationals.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from math import isqrt, prod

LIMIT = 2_000_000_000
BINARY = frozenset({31})
REPEATED = frozenset({3, 5, 7, 19, 223, 607})
CORE = BINARY | REPEATED
ABSENT = {13, 37, 61, 127, 151, 1783}
TARGET = (Fraction(257**186, 2**1489), Fraction(2**1490, 257**186))
# e >= 186 and 32 divides e, while a >= 1496.
SEEDS = (2**1496, 257**192)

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
    return q >= 2 and all(q % r for r in small_primes[:bisect_right(small_primes,isqrt(q))])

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
    v = 2
    while v <= LIMIT+1:
        h = v
        while h <= LIMIT+1:
            smooth.append(h)
            h *= 2
        v *= 257
    heap = []
    products = [(1, ())]

    def emit(value, subset):
        for h in smooth:
            q = h*value-1
            if 477<=q<=LIMIT and q%3==1 and q not in CORE|ABSENT and prime(q):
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
primes = sorted(closures)

# For any large terminal q, y=q+1=2^b*257^j, b>=1. The extra
# contribution C(q)-1 = 2/(y-2) <= (2*LIMIT/(LIMIT-2))/y.
# For j<j0 each dyadic tail of 1/y sums to at most 2/LIMIT.
# For j>=j0 include all b>=1 to obtain 257/(256*257^j0).
j0 = 0
while 257**j0 <= LIMIT:
    j0 += 1
s = Fraction(2*LIMIT,LIMIT-2)*(Fraction(2*j0,LIMIT)+Fraction(257,256*257**j0))
assert 0<s<1
# For nonnegative x_i, prod(1+x_i) <= 1/(1-sum x_i) when sum x_i<1.
large_terminal_product = 1/(1-s)

def upper(allowed, fixed, seed):
    # Each p with children follows its smallest child. These are disjoint
    # paths, since no prime has two consumers. For q's next parent p,
    # p >= 2q-1 gives unit(q)*ceiling(p)<=ceiling(q). An unknown parent
    # above the cutoff therefore adds at most ceiling(LIMIT).
    owner = {r:q for q in fixed for r in children[q]}
    weights, best = {}, {}
    leaves = []
    for p in reversed(allowed):
        if p in owner:
            q = owner[p]
            continuation = weights[q] if min(children[q])==p else 1
        else:
            continuation = max(ceiling(LIMIT),best.get(p,1))
        w = weights[p] = min(ceiling(p),unit(p)*continuation)
        if children[p]:
            r = min(children[p])
            best[r] = max(best.get(r,1),w)
        else:
            leaves.append(p)
    return unit(seed)*large_terminal_product*prod(weights[p] for p in leaves)

counts = Counter()
def explore(arms, absent, depth=0):
    counts['visited'] += 1
    counts['max_depth'] = max(counts['max_depth'],depth)
    full = arms[0]|arms[1]
    admissible = [p for p in primes if not closures[p]&absent and consistent(full|closures[p])]
    possible = []
    for i in (0,1):
        fixed = arms[i]
        allowed = [p for p in admissible if not closures[p]&arms[1-i]
                   and mass(fixed|closures[p]) < TARGET[i]]
        if not fixed.issubset(allowed) or upper(allowed,fixed,SEEDS[i]) < TARGET[i]:
            counts['binary_closed' if i==0 else 'repeated_closed'] += 1
            return
        possible.append(set(allowed))
    undecided = (possible[0]|possible[1])-full
    if not undecided:
        raise AssertionError('Unresolved state')
    p = min(undecided)
    for i in (0,1):
        if p in possible[i]:
            updated = list(arms)
            updated[i] = arms[i]|closures[p]
            explore(updated,absent,depth+1)
    explore(arms,absent|{p},depth+1)

explore((BINARY,REPEATED),frozenset())
print(f'{len(primes)} possible primes through {LIMIT}.')
print(dict(counts))
