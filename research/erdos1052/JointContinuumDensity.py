"""Upper density of normalized exponents consistent with any of the three actual arms."""
from pathlib import Path
from fractions import Fraction
import argparse
import json
p=argparse.ArgumentParser()
p.add_argument("--bits",type=int,default=16)
b=p.parse_args().bits
n=1<<b
# Allow a normalized value next to either endpoint to wrap.
cells={0,n-1}
for case in ('3967','4111','1783'):
    data=json.loads((Path(__file__).parent/f'joint-continuum-{case}-{b}.json').read_text())
    assert data['bits']==b
    cells.update(data['indices'])
# ln((x+1)/x) <= 1/x, and ln(2) > 2/3.
upper=sum(Fraction(3,2*(n+i)) for i in cells)
perbillion=(upper.numerator*10**9+upper.denominator-1)//upper.denominator
print(f"{len(cells)}/{n} cells; upper density ≤ {perbillion}/1000000000")
