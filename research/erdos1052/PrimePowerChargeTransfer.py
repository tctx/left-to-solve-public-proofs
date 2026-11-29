"""Check boundary separation for the exact normalized rotations in the joint certificate."""
from fractions import Fraction

def check(limit):
    power = 1
    smallest = (Fraction(1), 0)
    for j in range(1, limit + 1):
        power *= 257
        scale = 1 << (power.bit_length() - 1)
        gap = min(power - scale, 2 * scale - power)
        assert gap * (1 << 80) > scale
        if gap * smallest[0].denominator < smallest[0].numerator * scale:
            smallest = Fraction(gap, scale), j
    print(f"Both endpoint distances exceed 2^-80 for 1..{limit}; closest index {smallest[1]}.")

if __name__ == "__main__":
    check(8193)
