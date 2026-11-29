"""Find the first possible root after imposing forced companion factors."""
from math import gcd, isqrt
from RootFactorSieve import factors, survives


def primes_in_progression(step, limit):
    size = (limit - 1) // step + 1
    mask = bytearray([1]) * size
    for q in range(3, isqrt(limit) + 1, 2):
        if factors(q) != (q,) or step % q == 0:
            continue
        first = -pow(step, -1, q) % q
        if step * first + 1 == q:
            first += q
        mask[first:size:q] = bytes(len(range(first, size, q)))
    return (step * k + 1 for k in range(1, size) if mask[k])


def half_order(z, p):
    order = p - 1
    for q in set(factors(order)):
        while order % q == 0 and pow(z, order // q, p) == 1:
            order //= q
    return order // 2 if order % 2 == 0 else 0


def forbidden_factor(w, z):
    if w % 3 == 2 and gcd(w, 10*z) == 1:
        return True
    return factors(w) == (w,) and not survives(w, z)


def witness_indices(z):
    witnesses = {
        17: [12289, 56933377, 101377, 59393, 279553, 200490639361],
        257: [2195542048769],
    }[z]
    result = []
    for w in witnesses:
        # The only use of primality here is to compute the order via w-1.
        if w == 2195542048769:
            index = 11957248
        else:
            assert factors(w) == (w,)
            index = half_order(z, w)
        assert index and pow(z, index, w) == w - 1 and forbidden_factor(w, z)
        result.append(index)
    return result


def first_candidate(z, limit):
    lower = {17: 9, 257: 10}[z]
    excluded = {17: {11, 12, 13}, 257: {11, 13}}[z]
    indices = witness_indices(z)
    for p in primes_in_progression(3 * 2**(lower + 1), limit):
        d = half_order(z, p)
        if not d:
            continue
        t = (d & -d).bit_length() - 1
        if t < lower or t in excluded or not survives(p, z):
            continue
        if not any(d % k == 0 and (d // k) % 2 for k in indices):
            return p
    return None


if __name__ == "__main__":
    for z in (17, 257):
        print(z, first_candidate(z, 500000000), flush=True)
