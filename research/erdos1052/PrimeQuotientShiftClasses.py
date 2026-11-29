"""Sieve prime indices for which the cyclotomic quotient itself is prime."""
import argparse
from math import gcd, isqrt
from pathlib import Path

def primes_upto(bound):
    flags = bytearray([1]) * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound-p*p)//p+1)
    return [p for p in range(2, bound+1) if flags[p]]

def order_at(base, prime, multiple, factors):
    d = gcd(prime-1, multiple)
    if pow(base, d, prime) != 1:
        return None
    for factor in factors:
        while d % factor == 0 and pow(base, d//factor, prime) == 1:
            d //= factor
    return d

def discrete_log(prime, order, value):
    step = isqrt(order) + 1
    babies = {pow(256, k, prime): k for k in range(min(step, order))}
    stride = pow(256, -step, prime)
    value %= prime
    for block in range((order+step-1)//step):
        if value in babies:
            return (block*step+babies[value]) % order
        value = value*stride % prime

def sieve(period, limit, tables):
    small = primes_upto(limit)
    factors = [p for p in primes_upto(isqrt(period)+1) if period % p == 0]
    leftover = period
    for p in factors:
        while leftover % p == 0:
            leftover //= p
    if leftover > 1:
        factors.append(leftover)
    keep = bytearray([1])*period
    for p in factors:
        keep[::p] = bytes((period-1)//p+1)
    before = sum(keep)
    union = set()
    if tables:
        assert limit <= 10**16
        for filename in ('split3967-1e16.txt','split4111-1e16.txt','present1783-1e16.txt'):
            union.update(map(int,Path(__file__).with_name(filename).read_text().split()))
    certificates = []
    for q in small:
        if q in (2,257) or (q in union if tables else q%3 != 2 or q == 5):
            continue
        d = order_at(256,q,period,factors)
        if d is None:
            continue
        r = discrete_log(q,d,-258)
        if r is None or gcd(r,d) != 1:
            continue
        assert period%d == 0 and pow(256,d,q)==1 and (pow(256,r,q)+258)%q==0
        if keep[r::d].count(1):
            keep[r::d] = bytes(period//d)
            certificates.append((q,r,d))
    assert keep[1]
    return before,sum(keep),certificates

if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--period',type=int,default=12252240)
    ap.add_argument('--limit',type=int,default=100000)
    ap.add_argument('--tables',action='store_true')
    a=ap.parse_args()
    b,k,c=sieve(a.period,a.limit,a.tables)
    print(f'{k} of {b} invertible classes survive modulo {a.period}.')
    print('Witnesses (forbidden prime, index residue, index period):',c)
