"""Independently replay the binary fibre grid with an unpruned bitset convolution."""
from math import gcd, prod

N = 20
T = 2**N
modulus = prod((3, 5, 7, 11, 13, 17))
mask = (1 << T) - 1


def weights(seed, start):
    # Each bit pattern specifies exactly the positions occupied by one path.
    # Leading position start is mandatory, later occupied positions have odd gaps.
    by_end = [[] for _ in range(N + 1)]
    first = (2**start * seed - 1) % modulus
    if first % 3 == 1 and gcd(first, modulus) == 1:
        by_end[start].append((first, 2**(N-start)))
    options = {0}
    for end in range(start, N + 1):
        for residue, weight in by_end[end]:
            options.add(weight)
            for nxt in range(end + 1, N + 1, 2):
                r = (2**(nxt-end)*residue - 1) % modulus
                if r % 3 == 1 and gcd(r, modulus) == 1:
                    by_end[nxt].append((r, weight + 2**(N-nxt)))
    return options


assert pow(256, 15, modulus) == 1
for v in range(1, 16):
    if v % 3 == 0:
        continue
    bits = 1
    for s in range(19, 0, -2):
        combined = 0
        for w in weights(pow(256, v, modulus), s):
            combined |= bits << w
        bits = combined & mask
    maximum = bits.bit_length() - 1
    assert maximum < T - 13, (v, maximum)
    print(v, maximum, T - maximum)
