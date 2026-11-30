"""A k=19 Gaussian nonquartic witness whose exact odd order part is prime."""
from math import isqrt
from ChargedRootQuarticAudit import lucas
p, u, v, d = 1385189643336548353, 10486075817473, 5243037908737, 220169964367
for n in (p, u, v, d): lucas(n)
assert p+1==2*257**2*u and u%257 and u>10**13 and u+1==2*v
assert (p-1) % 2**22 == 2**21
assert pow(257,2**19*d,p)==p-1 and pow(257,2**20,p)!=1
assert pow(257,(p-1)//4,p)==p-1
a=2
while pow(a,(p-1)//2,p)!=p-1: a+=1
c,x=p,pow(a,(p-1)//4,p)
while x*x>p: c,x=x,c%x
y=isqrt(p-x*x)
assert x*x+y*y==p and pow(x+16*y,128,257)==256
print('Prime index, two prime child labels and quartic failure verified.')
print('Sum of squares:',x,y)
