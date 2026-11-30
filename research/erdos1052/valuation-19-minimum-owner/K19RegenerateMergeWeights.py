"""Recompute the sparse merge weights from the terminal states in a JSON packet."""
from functools import cache
from math import isqrt, prod
from pathlib import Path
import json
import sys

Q = 2**112
W = 2**96
PRIMES = []
for n in range(2,10000):
    if all(n % p for p in PRIMES if p <= isqrt(n)):
        PRIMES.append(n)


@cache
def witness(n):
    for p in PRIMES:
        if p*p > n:
            break
        if n % p == 0:
            return p
    return 0


def candidates(q, lower, upper):
    v = 2*q
    j = 0
    while v-1 < upper:
        x = v
        k = 1
        while x-1 <= lower:
            x *= 2
            k += 1
        while x-1 < upper:
            yield k,j,x-1
            x *= 2
            k += 1
        v *= 257
        j += 1


def ceiling(n,d):
    return -(-n//d)


def units(lower):
    return ceiling(2*Q,lower-1)


def regenerate(packet):
    cutoff = packet['T']
    cap_num,cap_den = packet['smooth_cap']
    constraints = []
    bounds = {}
    for state in packet['terminals']:
        possible,forced = state['possible'],state['forced']
        eligible = [q for q in possible if all((r+1)%q for r in forced)]
        x = prod(q+1 for q in possible)
        y = prod(possible)
        allowed = Q-ceiling(x*cap_num*Q*W,state['lo']*y*cap_den)
        for q in eligible:
            if q not in bounds:
                hi = min(256*cutoff+2,max(cutoff+1,2*q*q-1))
                bounds[q] = min((p for _,_,p in candidates(q,cutoff,hi)
                                 if not witness(p)),default=hi)
        constraints.append((eligible,allowed))
    margins = [a-sum(units(bounds[q]) for q in es) for es,a in constraints]
    assert all(m>=0 for m in margins)
    ids = {q:[] for q in bounds}
    for h,(es,_) in enumerate(constraints):
        for q in es:
            ids[q].append(h)
    for q in sorted(bounds,key=lambda q:(len(ids[q]),units(cutoff+1)-units(bounds[q]),q)):
        old = units(bounds[q])
        allowed = old+min(margins[j] for j in ids[q])
        lower = max(cutoff+1,ceiling(2*Q,allowed)+1)
        for j in ids[q]:
            margins[j] -= units(lower)-old
        bounds[q] = lower
    return [[q,lower,[[k,j,witness(p)] for k,j,p in candidates(q,cutoff,lower)]]
            for q,lower in sorted(bounds.items()) if lower>cutoff+1]


if __name__ == '__main__':
    for filename in sys.argv[1:]:
        packet = json.loads(Path(filename).read_text())
        assert packet['rows'] == regenerate(packet)
        print(f'{filename} reproduced')
