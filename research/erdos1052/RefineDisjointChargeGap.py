"""Check every residual of the quadrillion-index scan using the next outer inventory."""
import ast,sys
from pathlib import Path
from ConditionalSubfibreMass import load_record,test
root=Path(__file__).resolve().parent
lines=Path(sys.argv[1]).read_text().splitlines()
assert lines[0].startswith('rotation hits 1734 ') and lines[-1].startswith('all 1734 checked;')
indices=ast.literal_eval(lines[-1].partition('remaining ')[2])
assert indices==[316391995992980,393602908434581,729713355462697]
d=load_record(7478857,10**25)
for j in indices:
    ok,n=test(d,j,T=d['cutoff']);assert not ok
    print(j,'closed after',n,'nodes')
