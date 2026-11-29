"""Exact 20-bit scaled-mass certificate for all odd-omega nonsquarefree binary fibres.

The integer v=d/rad(d) is odd and coprime to 3. X=256^v. The compiled
state space uses only v modulo 15; all units are dyadic grid integers.
See UnmarkedNonsquarefreeFibre.md for the uniform bounds and forest argument.
"""
from math import gcd, prod

PRECISION = 20
GRID = 1 << PRECISION
SIEVE_PRIMES = (3, 5, 7, 11, 13, 17)
MODULUS = prod(SIEVE_PRIMES)


def leaf_choices(seed, offset):
    """Every possible pre-merge path, stopped at any vertex or absent."""
    first = (seed * (1 << offset) - 1) % MODULUS
    choices = {0}
    if first % 3 != 1 or gcd(first, MODULUS) != 1:
        return choices

    work = [(offset, first, 1 << (PRECISION-offset))]
    while work:
        position, residue, weight = work.pop()
        choices.add(weight)
        for width in range(1, PRECISION-position+1, 2):
            parent = ((residue << width) - 1) % MODULUS
            if parent % 3 != 1 or gcd(parent, MODULUS) != 1:
                continue
            end = position+width
            work.append((end,parent,weight+(1 << (PRECISION-end))))
    return choices


def remaining_sums(v):
    seed = pow(256, v, MODULUS)
    rows = [leaf_choices(seed,s) for s in range(1,PRECISION+1,2)]
    suffix_max = [0] * (len(rows)+1)
    for i in reversed(range(len(rows))):
        suffix_max[i] = suffix_max[i+1] + max(rows[i])
    sums = {0}
    for i, possible in enumerate(rows):
        lower = GRID-13-suffix_max[i+1]
        sums = {x+y for x in sums for y in possible if lower <= x+y < GRID}
    return sums, [len(row) for row in rows]


def verify():
    assert pow(256,15,MODULUS) == 1
    for v in range(1,16):
        if v % 3 == 0:
            continue
        residual, counts = remaining_sums(v)
        assert not residual, (v,residual)
        print(f'v={v:2}: {counts}; no sum in [{GRID-13}, {GRID-1}]')


if __name__ == '__main__':
    verify()
