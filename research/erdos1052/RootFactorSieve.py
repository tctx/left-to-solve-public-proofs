"""Exact trial division for the prime-factor scout note on Erdős #1052."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod


@cache
def factors(value):
    result = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            result.append(divisor)
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        result.append(value)
    return tuple(result)


def survives(p, z):
    odd_part = p - 1
    while odd_part % 2 == 0:
        odd_part //= 2
    if pow(z, 256 * odd_part, p) == 1:
        return False
    # p is already supplied by z^e+1. The other seeds are known simple primes.
    supplied = Counter({p: 1})
    pending = [3, 5, 7, p]
    simple = set()
    while pending:
        q = pending.pop()
        if q in simple:
            continue
        if q % 3 == 2 and q != 5:
            return False
        simple.add(q)
        for r in factors(q + 1):
            if r in (2, z):
                continue
            supplied[r] += 1
            if supplied[r] > 1:
                return False
            pending.append(r)
    return prod(Fraction(q + 1, q) for q in simple) < 2


def first_survivor(z, limit):
    for p in range(1537, limit + 1, 1536):
        if factors(p) == (p,) and survives(p, z):
            return p
    raise ValueError("no survivor up to the given limit")


if __name__ == "__main__":
    for base, expected in [(17, 11653633), (257, 9165313)]:
        result = first_survivor(base, expected)
        assert result == expected
        print(base, result)
