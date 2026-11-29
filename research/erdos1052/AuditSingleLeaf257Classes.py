"""Direct modular verification of all 16 one-leaf residue classes."""
from math import gcd

prime = 257
modulus = prime**8
rows = [
    (10578097582597128046, 10578097582597128048),
    (7384404512411492988, 7384404512411492990),
    (5556362138173311538, 5556362138173311540),
    (16627866499349823274, 16627866499349823276),
    (13754411608131270358, 13754411608131270360),
    (16094362198433252948, 16094362198433252950),
    (9303126636381360110, 9303126636381360112),
    (2, 4),
]
for j, (first, second) in enumerate(rows):
    assert 0 <= first < second < modulus and second == first + 2
    assert first % 2 == 0
    s = first + modulus
    assert (pow(256, s, prime * modulus) + 1 - prime * (1 - 2**(j+1))) % (prime * modulus) == 0
    assert gcd(first * second, modulus) == 1
assert len({r for pair in rows for r in pair}) == 16
assert (modulus + 2) % 3 == 0
assert rows[7] == (2, 4)
minimum = min(modulus + r for pair in rows[:7] for r in pair)
assert minimum == 24587510137774412339
print('Verified 16 raw residues and 14 classes after removing both block endpoints. Modulus', modulus, 'least odd representative', minimum)
