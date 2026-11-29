"""Prime-quotient obstructions from explicit finite chains of forced shift factors."""
from functools import cache
from math import gcd
from PrimeQuotientShiftClasses import primes_upto,order_at,discrete_log

@cache
def factors(n):
    v=n;ans=[];p=2
    while p*p<=v:
        if v%p==0:ans.append(p)
        while v%p==0:v//=p
        p+=1
    if v>1:ans.append(v)
    return ans

@cache
def forbidden_path(q):
    if q in (2,5,257):return None
    if q%3==2:return (q,)
    for r in factors(q+1):
        sub=forbidden_path(r)
        if sub:return (q,)+sub

def witnesses(limit,max_period):
    rows=[]
    for q in primes_upto(limit):
        path=forbidden_path(q)
        if not path:continue
        d=order_at(256,q,q-1,factors(q-1))
        if d>max_period:continue
        r=discrete_log(q,d,-258)
        if r is not None and gcd(r,d)==1:
            rows.append((d,r,q,path))
    return sorted(rows)

if __name__=='__main__':
    import sys
    for row in witnesses(int(sys.argv[1]),int(sys.argv[2])):print(*row)
