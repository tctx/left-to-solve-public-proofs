"""Lift the single-leaf congruence for a fixed even-support factor Q and odd t."""
from argparse import ArgumentParser
from itertools import combinations
from math import isqrt, prod

P = 257

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def power_sum(a, n, modulus):
    """Return a^n and 1+...+a^(n-1) in Z/modulus."""
    if n == 0:
        return 1, 0
    value, total = power_sum(a, n // 2, modulus)
    doubled_value = value * value % modulus
    doubled_sum = total * (1 + value) % modulus
    if n % 2:
        return doubled_value * a % modulus, (doubled_sum + doubled_value) % modulus
    return doubled_value, doubled_sum

def base_value(y, primes, modulus):
    """Compute Phi_(2Q)(y) from unit alternating geometric sums."""
    result = 1
    for size in range(len(primes) + 1):
        for chosen in combinations(primes, size):
            d = prod(chosen)
            term = power_sum(-y, d, modulus)[1]
            assert term % P
            result = result * pow(term, (-1) ** (len(primes) - size), modulus) % modulus
    return result

def lift(primes, t):
    assert primes and len(set(primes)) == len(primes) and len(primes) % 2 == 0
    assert all(prime(p) and p not in (2, P) for p in primes)
    assert t > 0 and t % 2 and t % P
    phi = prod(p - 1 for p in primes)
    if phi % P == 0:
        return None
    residue = 0
    period = 1
    for _ in range(7):
        next_period = P * period
        modulus = P * next_period
        x = pow(256, t, modulus)
        denominator = base_value(x, primes, modulus)
        goal = (1 - x - x*x) * denominator % modulus
        survivors = []
        for digit in range(P):
            candidate = residue + period * digit
            odd = candidate if candidate % 2 else candidate + next_period
            if base_value(pow(x, odd, modulus), primes, modulus) == goal:
                survivors.append(candidate)
        assert len(survivors) == 1, survivors
        residue, period = survivors[0], next_period
    assert (phi * (residue - 1) + 2) % P == 0
    first_odd = residue if residue % 2 else residue + period
    return residue, period, first_odd

if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('primes', nargs='+', type=int)
    parser.add_argument('--t', type=int, default=1)
    args = parser.parse_args()
    print(lift(args.primes, args.t))
