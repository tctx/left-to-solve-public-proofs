"""Outward enclosure of 257^j after binary normalization."""
from fractions import Fraction
from functools import cache

SCALE = 1 << 160

def exact(j):
    z=257**j
    b=1<<(z.bit_length()-1)
    return (z*SCALE)//b,(z*SCALE+b-1)//b

def multiply(a,b):
    low,high=a[0]*b[0],a[1]*b[1]
    if low < 2*SCALE*SCALE <= high:
        return None
    den=SCALE*(2 if low>=2*SCALE*SCALE else 1)
    return low//den,(high+den-1)//den

@cache
def basis(i):
    if i==0:return (257*SCALE//256,)*2
    prev=basis(i-1)
    return multiply(prev,prev) or exact(1<<i)

def bounds(j):
    ret=(SCALE,SCALE)
    for i in range(j.bit_length()):
        if (j>>i)&1:
            ret=multiply(ret,basis(i))
            if ret is None:
                ret=exact(j%(1<<(i+1)))
    return Fraction(ret[0],SCALE),Fraction(ret[1],SCALE)

if __name__=='__main__':
    for j in [*range(1,1025),52670,524288,4194304]:
        l,h=bounds(j);a,b=exact(j)
        assert l<=Fraction(a,SCALE)<=Fraction(b,SCALE)<=h and h-l<Fraction(1,2**80)
    print("Enclosures contain exact normalized endpoints at all test indices.")
