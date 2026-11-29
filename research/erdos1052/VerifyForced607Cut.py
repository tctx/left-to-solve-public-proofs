"""Standalone exact verification of the two small-prime supersets and mass bounds."""
from fractions import Fraction
from math import isqrt, prod

cutoff = 2**20
mandatory = {3, 5, 7, 19, 31, 223}
excluded = {13, 37, 61, 127, 151, 257, 607, 1783}
factor = list(range(cutoff + 2))
for d in range(2, isqrt(cutoff + 1) + 1):
    if factor[d] == d:
        for m in range(d * d, cutoff + 2, d):
            if factor[m] == m:
                factor[m] = d

def children(p):
    m = p + 1
    result = []
    while m > 1:
        q = factor[m]
        m //= q
        if q not in (2, 257):
            result.append(q)
    return result

def mass(p):
    return Fraction(p + 1, p)

for has_991 in (False, True):
    core = mandatory | ({991} if has_991 else set())
    ban = excluded | (set() if has_991 else {991})
    owner = {q: p for p in core for q in children(p)}
    labels = set()
    for p in range(3, cutoff + 1, 2):
        if factor[p] != p or p in ban:
            continue
        ds = children(p)
        if len(set(ds)) == len(ds) and all(q in labels and owner.get(q, p) == p for q in ds):
            labels.add(p)
    assert core <= labels
    expected = 28 if has_991 else 37
    assert len(labels) == expected, sorted(labels)
    bound = prod(map(mass, labels)) * Fraction(cutoff + 1, cutoff - 1)**len(labels) * Fraction(cutoff, cutoff - 12)
    floor = Fraction(2**25, 2**24 + 1) * Fraction(257**2, 257**2 + 1)
    assert bound < Fraction(9999, 5000) < floor
    print(has_991, sorted(labels), 'upper < 1.9998')
