"""Upper and lower Euler windows for a binary prime-index fibre and its whole
ordinary complement, on each of the three sole-repeated-257 support cases.
A reported index j is one plus the fibre charge C. A list named unresolved
means only that this cutoff or depth did not prove exclusion.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from math import gcd, isqrt, prod

from itertools import product
from pathlib import Path
import argparse
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--limit',type=int,default=10_000_000_000)
parser.add_argument('--case', choices=['3967','4111','1783'],required=True)
parser.add_argument('--lo',type=int,default=1)
parser.add_argument('--hi',type=int,default=2168)
parser.add_argument('--depth',type=int,default=24)
parser.add_argument('--bits',type=int,default=70)
parser.add_argument('--covers',help='write verified point-centered interval cover as JSON')
parser.add_argument('--radius',type=Fraction,default=Fraction(1,2**80))
parser.add_argument('--indices',type=int,nargs='+',default=None)
parser.add_argument("--index-file")
args = parser.parse_args()
if args.index_file:
    import json
    args.indices=json.loads(Path(args.index_file).read_text())
    assert args.indices
assert 1<=args.lo<=args.hi and args.limit>=607 and args.bits>=1 and args.radius>=0
LIMIT = args.limit
groups={'3967':({3,5,19,607},{7,223},{31,3967}),
        '4111':({3,5,19,607},{7,223},{31},{4111}),
        '1783':({3,5,19},{7,223,1783},{31,991},{4111})}[args.case]
CORE=frozenset().union(*groups)
filename={'3967':'split3967-1e16.txt','4111':'split4111-1e16.txt','1783':'present1783-1e16.txt'}[args.case]
assert 4111<=LIMIT<=10**16
@cache
def unit(p):
    return Fraction(p+1, p)

@cache
def ceiling(p):
    return Fraction(p+1, p-1)

@cache
def mass(points):
    return prod(unit(q) for q in points)

primes=[int(x) for x in (Path(__file__).resolve().parent/filename).read_text().split() if int(x)<=LIMIT]
assert primes==sorted(set(primes)) and CORE<=set(primes)
children={};closures={}
for p in primes:
    n=p+1
    for z in (2,257):
        while n%z==0:n//=z
    kids=[]
    for q in primes:
        if n==1 or q>n:break
        if n%q==0:kids.append(q);n//=q
    assert n==1,p
    children[p]=tuple(kids)
    closures[p]=frozenset({p}).union(*(closures[q] for q in kids))
small_primes=[p for p in range(2,200) if all(p%d for d in range(2,isqrt(p)+1))]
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
seed_tail = to_units(large_terminal_product)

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


placements=[]
for sides in product(range(2),repeat=len(groups)):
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
assert all(j>=1 for j in indices)
den=2**args.bits
# Track the normalized integer power by a rigorous fixed-point recurrence.
# Multiplying by 257/256 increments the target index; normalize by 2 if
# both endpoints exceed 2. Recompute exactly only when rounding straddles 2.
tracked=2**(args.bits+48)
last=0
bmin=bmax=tracked
def full_state(j):
    z=257**j
    h=z.bit_length()
    return (z*tracked//(2**(h-1)),roundup(z*tracked,2**(h-1)))

# Compute the mantissa interval in logarithmically many bounded-size
# products. If rounding straddles a dyadic boundary, use an exact power.
def multiply_span(left,right):
    lo=left[0]*right[0]
    hi=left[1]*right[1]
    middle=2*tracked*tracked
    if lo < middle <= hi:return None
    denominator=tracked*(2 if lo>=middle else 1)
    return lo//denominator,roundup(hi,denominator)

@cache
def power_span(i):
    if i==0:return tracked*257//256,tracked*257//256
    base=power_span(i-1)
    return multiply_span(base,base) or full_state(1<<i)

def exact_state(j):
    result=(tracked,tracked)
    for i in range(j.bit_length()):
        if j & (1<<i):
            result=multiply_span(result,power_span(i))
            if result is None:return full_state(j)
    return result

def outward(x):
    return x.numerator*tracked//x.denominator,roundup(x.numerator*tracked,x.denominator)

# Each cover is an open interval with integer endpoints in units of 1/tracked.
covers = {sides:[] for sides,*_ in placements}
raw = {sides:(outward(m[0])[0],outward(Fraction(2)/m[1])[1]) for sides,_,_,m in placements}
open_indices=[]
total=Counter()
margin=roundup(args.radius.numerator*tracked,args.radius.denominator)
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
    assert bmin>tracked+margin
    for sides,pools,known,masses in placements:
        pad=margin
        if bmax+pad<=raw[sides][0] or bmin-4*pad>=raw[sides][1]:
            continue
        if any(u+4*pad<bmin and bmax+4*pad<v for u,v in covers[sides]):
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
