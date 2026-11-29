"""Cover every binary component ratio in the 607-present repeat-257 branch.

Place next to JointAllocation186.py. The same verified-by-inspection path and
seed bounds apply for every allocation j>=186. This script permits the binary
target to vary continuously, and the other target is its reciprocal times 2.
"""
from fractions import Fraction
from itertools import product

from JointAllocation186 import CORE, SEEDS, closures, consistent, mass, primes, upper

GROUPS = ({3, 5, 19, 607}, {7, 223}, {31})
DEPTH = 10

def merge(intervals):
    """Merge overlapping closed rational intervals."""
    merged = []
    for low, high in sorted(intervals):
        if merged and low <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(high, merged[-1][1]))
        else:
            merged.append((low, high))
    return merged

def cover(binary, repeated, absent, low, high, depth, intervals):
    low = max(low, mass(binary))
    high = min(high, Fraction(2) / mass(repeated))
    if low > high:
        return
    candidates = [p for p in primes if not closures[p] & absent
                  and consistent(binary | repeated | closures[p])]
    possible_binary = [p for p in candidates if not closures[p] & repeated
                       and mass(binary | closures[p]) <= high]
    possible_repeated = [p for p in candidates if not closures[p] & binary
                         and mass(repeated | closures[p]) <= Fraction(2) / low]
    if not binary.issubset(possible_binary) or not repeated.issubset(possible_repeated):
        return
    low = max(low, Fraction(2) / upper(possible_repeated, repeated, SEEDS[1]))
    high = min(high, upper(possible_binary, binary, SEEDS[0]))
    if low > high:
        return
    remaining = (set(possible_binary) | set(possible_repeated)) - (binary | repeated)
    if not depth or not remaining:
        intervals.append((low, high))
        return
    p = min(remaining)
    if p in possible_binary:
        cover(binary | closures[p], repeated, absent, low, high, depth-1, intervals)
    if p in possible_repeated:
        cover(binary, repeated | closures[p], absent, low, high, depth-1, intervals)
    cover(binary, repeated, absent | {p}, low, high, depth-1, intervals)

all_intervals = []
for assignment in product((False, True), repeat=len(GROUPS)):
    binary = frozenset().union(*(group for group, chosen in zip(GROUPS, assignment) if chosen))
    intervals = []
    cover(binary, CORE - binary, frozenset(), Fraction(1), Fraction(2), DEPTH, intervals)
    all_intervals.extend(merge(intervals))

intervals = merge(all_intervals)
# The target is 2^{fractional_part(j*log2(257))}. The rotation is irrational
# because no positive power of 257 is a power of 2. Equidistribution bounds
# its upper natural density in this cover by sum log2(high/low).
# ln(2)>2/3, hence log2(high/low) <= 3*(high-low)/(2*low).
# Round each summand UP to denominator 2^80 before adding.
den = 2**80
ticks = 0
for low, high in intervals:
    width = 3*(high-low)/(2*low)
    whole, remainder = divmod(width.numerator*den, width.denominator)
    ticks += whole + bool(remainder)
density_bound = Fraction(ticks, den)
assert density_bound < Fraction(23, 10000)
print(len(intervals), "intervals; upper natural density at most", density_bound)
