"""Exact outward-rounded branch certificates for allocation indices j >= 186 on the repeat-257, 607-present branch.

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
parser.add_argument('--covers',help='write verified point-centered interval cover as JSON')
parser.add_argument('--radius',type=Fraction,default=Fraction(0))
parser.add_argument('--indices',type=int,nargs='+',default=None)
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

# Compact support representations. Every bit index denotes its prime in ascending order.
N = len(primes)
index = {p:i for i,p in enumerate(primes)}
universe = (1<<N)-1

def entries(mask):
    while mask:
        low_bit = mask & -mask
        yield low_bit.bit_length()-1
        mask ^= low_bit

def mask(points):
    return sum(1<<index[p] for p in points)

child = [tuple(index[q] for q in children[p]) for p in primes]
dependencies = [mask(closures[p]) for p in primes]
descendants = [0]*N
consumers = [0]*N
for i in range(N):
    for r in entries(dependencies[i]):
        descendants[r] |= 1<<i
    for r in child[i]:
        consumers[r] |= 1<<i

# Selecting i excludes any distinct consumer of a child of i, and
# every prime on either arm that would require that excluded consumer.
conflict = [0]*N
for i in range(N):
    for r in child[i]:
        for other in entries(consumers[r] & ~(1<<i)):
            conflict[i] |= descendants[other]

# Every weight is stored in integer units of 1/scale and rounded UP.
scale = 2**80
def roundup(m,n):
    return (m+n-1)//n
def to_units(r):
    return roundup(r.numerator*scale,r.denominator)
def mult(a,b):
    return roundup(a*b,scale)

units = list(map(lambda p:to_units(unit(p)),primes))
caps = list(map(lambda p:to_units(ceiling(p)),primes))
outside_cap = to_units(ceiling(LIMIT))
seed_tail = to_units(max(map(unit,SEEDS))*large_terminal_product)

def envelope(pool,known):
    # Each nonterminal follows its smallest odd simple child. It follows
    # at most one next parent, and each child has at most one parent.
    # For a parent q of p, q>=2p-1 implies unit(p)*ceiling(q)<=ceiling(p).
    owned = {}
    for i in entries(known):
        for r in child[i]:
            owned[r]=i
    w, best = {},{}
    result = seed_tail
    for i in reversed(list(entries(pool))):
        if i in owned:
            parent = owned[i]
            cont = w[parent] if min(child[parent])==i else scale
        else:
            cont = max(outside_cap,best.get(i,scale))
        w[i]=min(caps[i],mult(units[i],cont))
        if child[i]:
            c=min(child[i])
            best[c]=max(w[i],best.get(c,0))
        else:
            result=mult(result,w[i])
    return result

def explore(pools, known, masses, lower, upper, counts, depth=0):
    if counts['unresolved']: return
    counts['visited']+=1
    counts['max_depth']=max(counts['max_depth'],depth)
    pools=list(pools)
    for i in (0,1):
        gap=upper[i]-masses[i]
        if gap<=0:
            stable_right[i]=min(stable_right[i],masses[i])
            counts['mass_closed']+=1
            return
        # Inserting p would overshoot the side's target whenever
        # mass*(1+1/p)>=upper, equivalently p<=mass/(upper-mass).
        bound=masses[i]/gap
        k=bisect_right(primes,bound.numerator//bound.denominator)
        small=(pools[i] & ~known[i]) & ((1<<k)-1)
        if small:
            largest=small.bit_length()-1
            stable_right[i]=min(stable_right[i],masses[i]*unit(primes[largest]))
        for r in entries(small):
            pools[i] &= ~descendants[r]
        if known[i] & ~pools[i]:
            counts['required_closed']+=1
            return
        limit=envelope(pools[i],known[i])
        if limit*lower[i].denominator<lower[i].numerator*scale:
            stable_left[i]=max(stable_left[i],Fraction(limit,scale))
            counts['binary_closed' if i==0 else 'repeated_closed']+=1
            return
    remaining=(pools[0]|pools[1])&~(known[0]|known[1])
    if not remaining or depth>=args.depth:
        counts['unresolved']+=1
        return
    bit=remaining & -remaining
    x=bit.bit_length()-1
    for i in (0,1):
        if pools[i] & bit:
            # All smaller required children are already decided since we
            # always branch on the smallest undecided prime.
            assert (dependencies[x] & ~(known[i]|bit))==0
            pp=[v & ~conflict[x] for v in pools]
            pp[1-i] &= ~descendants[x]
            kk=list(known); kk[i]|=bit
            mm=list(masses); mm[i]*=unit(primes[x])
            explore(pp,kk,mm,lower,upper,counts,depth+1)
    explore([v & ~descendants[x] for v in pools],known,masses,lower,upper,counts,depth+1)

groups=({31},{3,5,19,607},{7,223})
placements=[]
for sides in product(range(2),repeat=3):
    arms=[frozenset(),frozenset()]
    for group,i in zip(groups,sides):
        arms[i]|=group
    known=[mask(a) for a in arms]
    pools=[universe,universe]
    for i in (0,1):
        for r in entries(known[i]):
            pools[1-i]&=~descendants[r]
    placements.append((sides,pools,known,[mass(a) for a in arms]))

indices=sorted(set(args.indices)) if args.indices else range(args.lo,args.hi+1)
assert all(j>=186 for j in indices)
den=2**args.bits
# Track the normalized integer power by a rigorous fixed-point recurrence.
# Multiplying by 257/256 increments the target index; normalize by 2 if
# both endpoints exceed 2. Recompute exactly only when rounding straddles 2.
tracked=2**(args.bits+48)
last=0
bmin=bmax=tracked
def exact_state(j):
    z=257**j
    h=z.bit_length()
    return (z*tracked//(2**(h-1)),roundup(z*tracked,2**(h-1)))

def outward(x):
    return x.numerator*tracked//x.denominator,roundup(x.numerator*tracked,x.denominator)

# Each cover is an open interval with integer endpoints in units of 1/tracked.
covers = {sides:[] for sides,*_ in placements}
raw = {sides:(outward(m[0])[0],outward(Fraction(2)/m[1])[1]) for sides,_,_,m in placements}
open_indices=[]
total=Counter()
for j in indices:
    if j!=last+1:
        bmin,bmax=exact_state(j)
    else:
        low,high=257*bmin,257*bmax
        if low<512*tracked<=high:
            bmin,bmax=exact_state(j)
        else:
            div=512 if low>=512*tracked else 256
            bmin,bmax=low//div,roundup(high,div)
    last=j
    for sides,pools,known,masses in placements:
        if bmax<=raw[sides][0] or bmin>=raw[sides][1]:
            continue
        if any(u<bmin and bmax<v for u,v in covers[sides]):
            total['covered_placements']+=1
            continue
        b_lo=Fraction(bmin,tracked)
        b_hi=Fraction(bmax,tracked)
        lower=(b_lo-args.radius,2/b_hi-args.radius)
        upper=(b_hi+args.radius,2/b_lo+args.radius)
        if any(m>=u for m,u in zip(masses,upper)):
            continue
        stable_left=[Fraction(1),Fraction(1)]
        stable_right=[Fraction(2),Fraction(2)]
        counts=Counter()
        explore(pools,known,masses,lower,upper,counts)
        total['viable_placements']+=1
        total['visited']+=counts['visited']
        total['max_depth']=max(total['max_depth'],counts['max_depth'])
        if counts['unresolved']:
            open_indices.append(j)
        else:
            left=max(stable_left[0],2/stable_right[1])
            right=min(stable_right[0],2/stable_left[1])
            assert left<b_lo and b_hi<right
            l=outward(left)[1];r=outward(right)[0]
            # Merge overlapping open rational intervals for this placement.
            out=[]
            for a,b in covers[sides]:
                if a<r and l<b: l=min(l,a);r=max(r,b)
                else:out.append((a,b))
            covers[sides]=out+[(l,r)]
        if counts['unresolved']:print(j,sides,dict(counts),flush=True)
if args.covers:
    import json
    from pathlib import Path
    Path(args.covers).write_text(json.dumps(dict(scale=tracked,intervals={str(k):v for k,v in covers.items()})))
print('eligible small primes:',N,'cutoff:',LIMIT)
print('aggregate:',dict(total))
print('unresolved indices:',sorted(set(open_indices)))
