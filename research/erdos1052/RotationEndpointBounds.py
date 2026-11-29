"""Separate the normalized powers of 257 from both dyadic endpoints."""
import argparse
p=argparse.ArgumentParser()
p.add_argument("--hi",type=int,default=524288)
hi=p.parse_args().hi
scale=1<<160
lo=up=scale
pad=scale>>80
for j in range(1,hi+1):
    # Multiplication by 257/256 represents multiplication by 257 up to a dyadic unit.
    lower,upper=257*lo,257*up
    if lower < 512*scale <= upper:
        z=257**j
        base=1<<(z.bit_length()-1)
        lo=(z*scale)//base
        up=(z*scale+base-1)//base
    else:
        den=512 if lower>=512*scale else 256
        lo=lower//den
        up=(upper+den-1)//den
    assert scale+pad < lo <= up < 2*scale-pad, j
print(f"Both normalized endpoints separated by more than 2^-80 for every exponent in 1..{hi}.")
