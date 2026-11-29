"""Independent integer/rational audit of the 607-present 3967/4111 alternative.
Generate smooth multipliers times squarefree candidate subsets, without a
least-factor sieve, and verify both a deliberately looser bound and the
quoted exact maximum.
"""
from fractions import Fraction as R
from math import prod,isqrt
T=1048576
C={3,5,7,19,31,223,607}
absent={13,37,61,127,151,257,1783,3967,4111}
labels=(3,5,7,19,31,223,607,8191,16381,16447,19423,37633,63487,131071,155383,253951,262111,263167,507901,524221,524287,528391,602143,1019713,1048447,1048573)
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def beta(p):return R(p+1,p)
def tail(p):return R(p+1,p-1)
children={}; needed={}
for x in labels:
    assert prime(x)
    z=x+1
    while z%2==0:z//=2
    while z%257==0:z//=257
    ds=tuple(p for p in labels if z%p==0)
    assert prod(ds)==z and all(p<x for p in ds)
    children[x]=ds
    needed[x]={x}.union(*(needed[p] for p in ds))

# A smallest missing true ordinary prime must be in this generated table.
counter=0
def check_product(z,ds):
    global counter
    h=2
    while h*z<=T+1:
        m=h*z
        while m<=T+1:
            p=m-1;counter+=1
            if p not in absent and p not in labels and prime(p):
                forced=C.union(*(needed[x] for x in ds))
                uses=list(ds)+[q for x in forced for q in children[x]]
                assert len(uses)!=len(set(uses)) or prod(beta(x) for x in forced|{p})>=2,(p,ds)
            m*=257
        h*=2
def generate(i,z,ds):
    check_product(z,ds)
    for j in range(i,len(labels)):
        p=labels[j]
        if 2*p*z>T+1:break
        generate(j+1,z*p,ds+(p,))
generate(0,1,())

max_exact=R();max_simple=R();count=0
# Arithmetic performed directly with the four smooth-leaf ranges c=0,1,2,>=3.
inverse=R(2,2**21)+R(2,257*2**12)+R(2,257**2*2**4)+R(257,256*257**3)
known_tail=1/(1-R(2*(T+1),T-1)*inverse)
assert known_tail<1/(1-R(32,T))
def recurse(i,S,U,m):
    global max_exact,max_simple,count
    if i==len(labels):
        if not C<=S:return
        count+=1;tops=S-U
        max_simple=max(max_simple,m/(1-R(32,T))*tail(T)**len(tops))
        prod_exact=m*known_tail
        for x in tops:
            a=2*x
            while a<=T+1:a+=2*x
            prod_exact*=R(a,a-2)
        max_exact=max(max_exact,prod_exact)
        return
    p=labels[i]
    if p not in C:recurse(i+1,S,U,m)
    ds=set(children[p])
    if ds<=S and not ds&U and m*beta(p)<2:
        recurse(i+1,S|{p},U|ds,m*beta(p))
recurse(0,set(),set(),R(1))
expected=R(19300967324619053644163399341860247833140445822651106192261120,9651363063878018595948467520737561203785924401758343453159343)
floor=R(2**25,2**24+1)*R(257**32,257**32+1)
assert count==4464 and max_exact==expected and max_exact<=max_simple<floor
print('emitted products, exact legal-prefix count',counter,count)
print('same exact maximum',max_exact)
print('independent coarse upper <',R((max_simple*10**9).__ceil__(),10**9))
