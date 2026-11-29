"""Erdős 1052, repeat-257 branch, 223 present, 1783 absent.

Conditional on the framework path-product inequality (master_gen), this
exact-arithmetic certificate forces 607. The finite graph contains every
possible simple prime up to LIMIT even when enclosing a larger number.
"""
from fractions import Fraction
from functools import cache
from math import isqrt, prod

LIMIT = 131072
CORE = frozenset((3, 5, 7, 19, 31, 223))
FORBIDDEN = frozenset((13, 37, 61, 127, 151, 607, 1783))
OWNER = {3: 5, 5: 19, 7: 223}

smallest = list(range(LIMIT + 2))
for i in range(2, isqrt(LIMIT + 1) + 1):
    if smallest[i] == i:
        for n in range(i*i, LIMIT + 2, i):
            if smallest[n] == n:
                smallest[n] = i

@cache
def children(p):
    """Include multiplicity to detect square and double consumption."""
    n = p + 1
    out = []
    while n > 1:
        r = smallest[n]
        if r not in (2, 257):
            out.append(r)
        n //= r
    return tuple(out)

def unit(q):
    return Fraction(q+1, q)

def ceiling(q):
    return Fraction(q+1, q-1)

closures = {}
for p in range(3, LIMIT + 1, 2):
    if smallest[p] != p or p == 257 or p in FORBIDDEN:
        continue
    if p not in CORE and (p < 477 or p % 3 != 1):
        continue
    factors = children(p)
    if not all(q in closures for q in factors):
        continue
    closure = frozenset((p,)).union(*(closures[q] for q in factors))
    required = CORE | closure
    consumed = [r for q in required for r in children(q)]
    if len(consumed) != len(set(consumed)) or prod(map(unit, required)) >= 2:
        continue
    closures[p] = closure

# master_gen chooses the least simple divisor of the shift as the path edge.
# An unlisted parent above LIMIT has weight at most ceiling(LIMIT).
weights = {}
for p in reversed(closures):
    parents = [q for q in weights if children(q) and min(children(q)) == p]
    next_weight = weights[OWNER[p]] if p in OWNER else max([ceiling(LIMIT), *(weights[q] for q in parents)])
    weights[p] = min(ceiling(p), unit(p) * next_weight)

small_roots = [p for p in closures if not children(p)]
# For a remaining leaf p, y=p+1=2^b*257^j with b>=1 and y>LIMIT.
# Its excess above 1 is 2/(y-2) <= (2*LIMIT/(LIMIT-2))/y.
# For each j<=2 the dyadic tail sums to <=2/LIMIT. For j>=3
# include every b>=1, whose reciprocal sum over both indices is 1/(256*257^2).
# The finite product of (1+x_i) is bounded by 1/(1-sum x_i).
s = Fraction(2*LIMIT, LIMIT-2) * (Fraction(6,LIMIT) + Fraction(1,256*257**2))
upper = prod(weights[q] for q in small_roots) / (1-s)
upper *= unit(2**24) * unit(257**2)
assert upper < Fraction(199983, 100000) < 2
print(len(closures), "eligible small primes;", "terminal primes", small_roots)
print("exact upper bound", upper, "approximately", float(upper))
