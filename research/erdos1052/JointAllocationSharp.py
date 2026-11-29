"""Exact interval certificates for allocation indices j >= 186 on the repeat-257, 607-present branch.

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
from math import gcd, isqrt, prod

from itertools import product
import argparse
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--limit',type=int,default=10_000_000_000)
parser.add_argument('--lo',type=int,default=186)
parser.add_argument('--hi',type=int,default=2168)
parser.add_argument('--depth',type=int,default=24)
parser.add_argument('--bits',type=int,default=70)
parser.add_argument('--radius',type=Fraction,default=Fraction(0))
args = parser.parse_args()
assert 186<=args.lo<=args.hi and args.limit>=607 and args.bits>=1 and args.radius>=0
LIMIT = args.limit
BINARY = frozenset({31})
REPEATED = frozenset({3, 5, 7, 19, 223, 607})
CORE = BINARY | REPEATED
ABSENT = {13, 37, 61, 127, 151, 1783}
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
limit_tail = 2**85
j0 = 0
while 257**j0 <= limit_tail:
    j0 += 1
s = Fraction(2*limit_tail,limit_tail-2)*(Fraction(2*j0,limit_tail)+Fraction(257,256*257**j0))
assert 0<s<1
# Between the main cutoff and limit_tail enumerate all pure terminal shapes.
# Every actual prime > LIMIT avoids these small divisors. It is safe to
# include composites left by this sieve since all factors exceed 1.
large_terminal_product = 1/(1-s)
test_primes = [p for p in small_primes if p<200]
v=1
while 2*v<=limit_tail:
    y=2*v
    while y<=limit_tail:
        q=y-1
        if q>LIMIT and q%3==1 and all(q%p for p in test_primes):
            large_terminal_product *= ceiling(q)
        y*=2
    v*=257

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
def explore(arms, absent, min_targets, max_targets, depth=0):
    counts['visited'] += 1
    counts['max_depth'] = max(counts['max_depth'],depth)
    full = arms[0]|arms[1]
    admissible = [p for p in primes if not closures[p]&absent and consistent(full|closures[p])]
    possible = []
    for i in (0,1):
        fixed = arms[i]
        allowed = [p for p in admissible if not closures[p]&arms[1-i]
                   and mass(fixed|closures[p]) < max_targets[i]]
        if not fixed.issubset(allowed) or upper(allowed,fixed,SEEDS[i]) < min_targets[i]:
            counts['binary_closed' if i==0 else 'repeated_closed'] += 1
            return
        possible.append(set(allowed))
    undecided = (possible[0]|possible[1])-full
    if not undecided or depth>=args.depth:
        counts['unresolved'] += 1
        return
    p = min(undecided)
    for i in (0,1):
        if p in possible[i]:
            updated = list(arms)
            updated[i] = arms[i]|closures[p]
            explore(updated,absent,min_targets,max_targets,depth+1)
    explore(arms,absent|{p},min_targets,max_targets,depth+1)


# Around each target use a dyadic interval rounded outward to args.bits binary places.
# Caps are tested against the lower endpoint, while candidate masses are
# tested against the upper endpoint, so the same tree handles the entire interval.
den = 2**args.bits
def enclose(x):
    lo,rem = divmod(x.numerator*den,x.denominator)
    return Fraction(lo,den)-args.radius,Fraction(lo+bool(rem),den)+args.radius

groups = ({31},{3,5,19,607},{7,223})
counts_total = Counter()
unresolved = []
for j in range(args.lo,args.hi+1):
    z = 257**j
    h = z.bit_length()
    targets = (Fraction(2*z,2**h),Fraction(2**h,z))
    windows = [enclose(x) for x in targets]
    lo = tuple(x[0] for x in windows)
    hi = tuple(x[1] for x in windows)
    for assignment in product(range(2),repeat=3):
        arms = [frozenset(),frozenset()]
        for k,side in enumerate(assignment):
            arms[side] |= groups[k]
        if any(mass(arm)>=cap for arm,cap in zip(arms,hi)):
            continue
        counts.clear()
        explore(arms,frozenset(),lo,hi)
        print(j,assignment,dict(counts),flush=True)
        counts_total['max_depth'] = max(counts_total['max_depth'],counts['max_depth'])
        counts_total.update({k:v for k,v in counts.items() if k!='max_depth'})
        if counts['unresolved']:
            unresolved.append((j,assignment))
print('eligible simple primes:',len(primes),'cutoff:',LIMIT)
print('aggregate counts:',dict(counts_total))
print('unresolved:',unresolved)
