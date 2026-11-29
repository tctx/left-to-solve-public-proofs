"""Check the two truncation formulas on all admissible indices up to a limit."""
import argparse
from itertools import combinations
from math import prod

def prime_support(n):
    primes = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            primes.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        primes.append(n)
    return primes

def verify(d):
    primes = prime_support(d)
    radical = prod(primes)
    x = 256**(d//radical)
    degree = prod(p-1 for p in primes)
    numerator = denominator = 1
    for size in range(len(primes)+1):
        for support in combinations(primes, size):
            term = x**prod(support) + 1
            if (len(primes)-size) % 2:
                denominator *= term
            else:
                numerator *= term
    value, residue = divmod(numerator, denominator)
    assert residue == 0
    if len(primes)%2:
        scale = x**(degree-2)
        expected, forbidden = x*x-x+1, 97
    else:
        scale = x**(degree-1)
        expected, forbidden = x+1, 257
    ceiling = (value+scale-1)//scale
    assert ceiling == expected and ceiling%forbidden == 0 and ceiling%2 == 1, d
    return len(primes)%2

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--limit',type=int,default=5000)
    args=ap.parse_args()
    counts=[0,0]
    for d in range(5,args.limit+1,2):
        if d%3:
            counts[verify(d)]+=1
    print('Even prime support:',counts[0],'; odd prime support:',counts[1])
