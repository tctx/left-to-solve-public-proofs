"""Independently replay local-extension receipts by exhausting compatible subsets."""
import argparse
import json
import re
from fractions import Fraction
from math import prod
from pathlib import Path


def replay_pool(support, candidates, divisors, t, h):
    kept = set(candidates)
    factors = {int(p): d for p,d in divisors.items()}
    assert not kept.intersection(factors)
    assert all(1 < d < p and p % d == 0 for p,d in factors.items())
    roots = [q for q in support if all((v+1) % q for v in support)]
    stems = {2}
    for q in roots:
        stems |= {m*q for m in stems if m*q <= h+1}
    observed = set()
    for child in [1, *kept]:
        for stem in stems:
            n = child*stem
            while n <= h+1:
                m = n
                while m <= h+1:
                    if t < m-1:
                        observed.add(m-1)
                    m *= 257
                n *= 2
    assert observed == kept.union(factors)


def intersects(support, pool, h, smooth, lo, hi):
    # Exhaust every compatible selection, without suffix pruning. A parent
    # consumes its ordinary children. Each chosen parent becomes a free root.
    states = [(frozenset(q for q in support if all((v+1)%q for v in support)),
               prod(Fraction(q+1,q) for q in support))]
    for p in sorted(pool):
        ordinary = p+1
        for q in (2,257):
            while ordinary%q == 0:
                ordinary //= q
        additions = []
        for roots, mass in states:
            children = {q for q in roots if ordinary%q == 0}
            if prod(children) == ordinary:
                additions.append(((roots-children)|{p},mass*Fraction(p+1,p)))
        states.extend(additions)
    return any(m < hi and m*smooth*Fraction(h+1,h-1)**len(roots) > lo
               for roots,m in states)


def main():
    if not __debug__:
        raise SystemExit("Replay requires enabled Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scratch', type=Path)
    parser.add_argument('receipt', type=Path)
    args = parser.parse_args()
    data = json.loads(args.receipt.read_text())
    t,h = data['cutoff'],data['horizon']
    assert (t,h) == (10**13,10**16)
    smooth = Fraction(h-1,h-34)
    assert Fraction(data['smooth']) == smooth
    for key, entry in data['inventories'].items():
        replay_pool(list(map(int,key.split(','))),entry['candidates'],entry['divisors'],t,h)
    source = (args.scratch/'K19FineNumbers.lean').read_text()
    for case, row in data['cases'].items():
        assert row['pairs'] == json.loads((args.scratch/f'K19AllOpen{case}.json').read_text())
        bounds = list(map(int,re.search(r'\('+case+r',⟨([\d,]+)⟩\)',source)[1].split(',')))[1:]
        outcomes = []
        for sides in row['pairs']:
            result = []
            for i, support in enumerate(sides):
                pool = data['inventories'][','.join(map(str,support))]['candidates']
                lo,hi = [Fraction(x,2**96) for x in bounds[2*i:2*i+2]]
                result.append(intersects(support,pool,h,smooth,lo,hi))
            outcomes.append(result)
        assert outcomes == row['sides_may_intersect']
        print(f'{case}: replay agrees on {len(outcomes)} pairs',flush=True)


if __name__ == '__main__':
    main()
