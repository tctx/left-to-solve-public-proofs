"""Check all dyadic budgets 1 through 10 for a unitary-perfect integer with sole repeat 257."""
from fractions import Fraction
from itertools import combinations
from math import prod

def mass(p):
    return Fraction(p+1, p)

rows = (3, 5, 7, 11, 13, 19, 23)
for a in range(1, 9):
    target = Fraction(2**(a+1), 2**a+1)
    lower = target * Fraction(257**2, 257**2+1)
    checked = 0
    for size in range(len(rows)+1):
        for selected in combinations(rows, size):
            if 5 in selected and 11 in selected:
                continue
            if (13 in selected and 7 not in selected) or (19 in selected and 5 not in selected):
                continue
            b = a - sum(((p+1) & -(p+1)).bit_length()-1 for p in selected)
            if b < 1:
                continue
            prefix = prod(map(mass, selected))
            if prefix >= target:
                continue
            # At least one remaining prime exceeds a million by the 257 valuation.
            # Every other remaining prime exceeds 23; each occupies ≥1 dyadic unit.
            ceiling = prefix * Fraction(25,24)**(b-1) * Fraction(1000001,1000000)
            assert ceiling < lower, (a,selected)
            checked += 1
    print('a',a,'compatible prefixes checked',checked)
assert (2**9+1)%9==0 and (2**10+1)%25==0
