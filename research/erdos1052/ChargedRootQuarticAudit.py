"""Exact Lucas certificates and quadratic-form checks for the public counterexample."""
from math import gcd, isqrt

P = 1378678062943567873
U = 10436782259713
V = 5218391129857
D = 73044992179
K = 19
X, Y = 448841727, 1084997312

def factor(n):
    ans = []
    q = 2
    while q*q <= n:
        while n % q == 0:
            ans.append(q)
            n //= q
        q = 3 if q == 2 else q+2
    return ans+([n] if n>1 else [])

verified = {2}
def lucas(n):
    if n in verified:
        return
    f = factor(n-1)
    for q in set(f):
        lucas(q)
    x = 1
    for q in f: x *= q
    assert x == n-1
    for a in range(2,n):
        if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(f)):
            verified.add(n)
            return
    raise ArithmeticError(n)

for q in (257,P,U,V,283,487,529999):
    lucas(q)
assert P+1==2*257**2*U and U%257 and U>10**13 and U+1==2*V
assert P%(2**(K+3))==1+2**(K+2)
assert D==283*487*529999 and D%2
assert pow(257,2**K*D,P)==P-1 and pow(257,(P-1)//4,P)==P-1
assert X*X+Y*Y==P and pow(X+16*Y,128,257)==256
print('Verified all identities and',len(verified),'primes by complete Lucas certificates.')
