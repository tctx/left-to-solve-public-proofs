"""Screen exact shallow supports against an Euler window using integer witnesses."""
import argparse
import json
import re
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path

from ray_certificate import proper_divisor


@cache
def inventory(support, cutoff, horizon):
    if not 1 < cutoff < horizon or 2 * cutoff**2 <= horizon + 1:
        raise ValueError("horizon must permit at most one exterior child")
    free = {q for q in support if all((p + 1) % q for p in support)}
    basis = {1}
    for q in sorted(free):
        basis.update([m*q for m in basis if 2*m*q <= horizon+1])
    stems = set()
    for m in basis:
        power = 2*m
        while power <= horizon+1:
            stem = power
            while stem <= horizon+1:
                stems.add(stem)
                stem *= 2
            power *= 257
    stems = sorted(stems)
    todo = [1]
    retained = set()
    rejected = {}
    while todo:
        child = todo.pop()
        for stem in stems:
            p = stem*child-1
            if p > horizon:
                break
            if p <= cutoff or p in retained or p in rejected:
                continue
            d = proper_divisor(p)
            if d:
                assert 1 < d < p and p % d == 0
                rejected[p] = d
            else:
                retained.add(p)
                todo.append(p)
    return sorted(retained), rejected


def screen(support, candidates, lo, hi, horizon, smooth):
    mass = prod(Fraction(p+1, p) for p in support)
    roots = {p for p in support if all((v+1) % p for v in support)}
    tail = Fraction(horizon+1, horizon-1)
    suffix = [Fraction(1)] * (len(candidates)+1)
    for i in reversed(range(len(candidates))):
        p = candidates[i]
        suffix[i] = suffix[i+1] * Fraction(p+1, p)

    # Every ordinary child must be present and can belong to only one parent.
    # Removing known factors from p+1 must leave only powers of 2 and 257.
    ordinary = {}
    for p in candidates:
        n = p+1
        for base in (2, 257):
            while n % base == 0:
                n //= base
        ordinary[p] = n

    def visit(i, value, free):
        if value >= hi:
            return False
        count = len(candidates)-i
        if value*suffix[i]*smooth*tail**(len(free)+count) <= lo:
            return False
        if not count:
            return True
        if visit(i+1, value, free):
            return True
        p = candidates[i]
        consumed = {q for q in free if (p+1) % q == 0}
        if prod(consumed) != ordinary[p]:
            # A retained composite may divide the same integer as a true child.
            # If selected it is a fictitious branch. On a physical branch all
            # free labels are prime and the ordinary part is squarefree.
            return False
        return visit(i+1, value*Fraction(p+1,p), (free-consumed) | {p})

    return visit(0, mass, roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scratch', type=Path)
    parser.add_argument('cases', type=int, nargs='+')
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    cutoff, horizon = 10**13, 10**16
    smooth = Fraction(horizon-1, horizon-34)
    boxes = dict((int(k), list(map(int, raw.split(',')))) for k, raw in
                 re.findall(r'\((\d+),⟨([\d,]+)⟩\)', (args.scratch/'K19FineNumbers.lean').read_text()))
    report = {'cutoff': cutoff, 'horizon': horizon, 'smooth': str(smooth), 'cases': {}, 'inventories': {}}
    for case in args.cases:
        _, *window = boxes[case]
        pairs = json.loads((args.scratch/f'K19AllOpen{case}.json').read_text())
        outcomes = []
        for pair in pairs:
            possible = []
            for side, support in enumerate(pair):
                candidates, factors = inventory(tuple(support), cutoff, horizon)
                key = ','.join(map(str,support))
                report['inventories'][key] = {'candidates': candidates, 'divisors': factors}
                lo, hi = [Fraction(x, 2**96) for x in window[2*side:2*side+2]]
                possible.append(screen(support,candidates,lo,hi,horizon,smooth))
            outcomes.append(possible)
        report['cases'][case] = {'pairs': pairs, 'sides_may_intersect': outcomes}
        print(f'{case}: {sum(not all(x) for x in outcomes)}/{len(pairs)} pairs excluded numerically', flush=True)
    args.receipt.write_text(json.dumps(report, separators=(',',':'))+'\n')


if __name__ == '__main__':
    main()
