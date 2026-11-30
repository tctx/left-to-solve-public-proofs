"""Replay the five two-cutoff research certificates from a single JSON file."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod,gcd
from pathlib import Path
import json,sys

if not __debug__: raise SystemExit('Replay requires assertions')
data=json.loads(Path(sys.argv[1]).read_text());ps=data['primes'];idx={p:i for i,p in enumerate(ps)}
T,H,W=10**13,10**16,2**96
assert ps==sorted(set(ps)) and ps[-1]<=T and min(ps)>2
children=[[j for j,q in enumerate(ps[:i]) if (p+1)%q==0] for i,p in enumerate(ps)]
for i,p in enumerate(ps):
 n=p+1
 for base in (2,257):
  while n%base==0:n//=base
 assert n==prod(ps[j] for j in children[i])
above=list(map(lambda x:int(x,16),data['above']));clash=list(map(lambda x:int(x,16),data['clash']))
reach=[1<<i for i in range(len(ps))];parents=[[] for p in ps]
for i in reversed(range(len(ps))):
 for j in children[i]:reach[j]|=reach[i];parents[j].append(i)
for i in range(len(ps)):
 possible=0
 for j in children[i]:
  for v in parents[j]:
   if v!=i:possible|=reach[v]
 assert above[i]&~reach[i]==clash[i]&~possible==0
assert [[ps[i] for i in g] for g in data['groups']]==[[3,5,19],[7,223,1783],[31,991],[4111]]
@cache
def values(mask):
 return frozenset(p for i,p in enumerate(ps) if mask>>i&1)
def mass(S):return Fraction(prod(p+1 for p in S),prod(S))
def bound(K,Q,h,cap):
 root=sum(all((v+1)%q for v in K) for q in Q)
 return mass(Q)*Fraction(h+1,h-1)**root*cap
for K,U,outer,proof in data['inventories']:
 k,u,o=set(K),set(U),set(outer);assert k<=u<=set(ps) and all(T<p<=H for p in o)
 owned={q for q in k if any((v+1)%q==0 for v in k)}
 factors=dict(proof);assert all(1<d<p and p%d==0 for p,d in proof)
 stems={1}
 for q in sorted(u-owned):stems|={m*q for m in stems if 2*m*q<=H+1}
 found=set()
 for a in o|{1}:
  for b in stems:
   v=2*a*b
   while v<=H+1:
    z=v
    while z<=H+1:
     if T<z-1:found.add(z-1)
     z*=257
    v*=2
 assert found==o|set(factors) and o.isdisjoint(factors)
proven={2}
for n,(fs,a) in sorted(((int(p),v) for p,v in data['primality'].items())):
 assert n>2 and fs and prod(fs)==n-1 and all(q in proven for q in fs)
 assert pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(fs))
 proven.add(n)
for case,rec in data['cases'].items():
 lo=[Fraction(rec['box'][i],W) for i in (0,2)];hi=[Fraction(rec['box'][i],W) for i in (1,3)]
 def deep(t,K,Q,s):
  tag=t[0]
  if tag==0:assert hi[s]<=mass(K)
  elif tag==1:assert bound(K,Q,H,Fraction(H-1,H-34))<=lo[s]
  elif tag==2:
   _,q,p=t;assert q in proven and q not in Q and p in K and (p+1)%q==0 and q not in (2,257)
  elif tag==3:
   _,q,p,v=t;assert {q,p,v}<=K and p!=v and (p+1)%q==(v+1)%q==0
  else:
   _,p,l,r=t;assert tag==4 and p in Q-K
   deep(l,K,Q-{p},s);deep(r,K|{p},Q,s)
 for s,n,t in rec['partial']:
  K,U,o,_=data['inventories'][n]
  deep(t,set(K),set(U+o),s)
 def choose(p,s,k,u):
  kk=k.copy();uu=[v&~clash[p] for v in u]
  kk[s]|=1<<p;uu[1-s]&=~above[p]
  return kk,uu
 count=Counter()
 def shallow(t,k,u,g):
  tag,p,*nodes=t;count[tag]+=1;s=tag%2
  if tag<2:assert k[s]&~u[s]
  elif tag<4:assert hi[s]<=mass(values(k[s]))
  elif tag<6:assert bound(values(k[s]),values(u[s]),T,Fraction(T-1,T-15))<=lo[s]
  elif tag<8:
   assert hi[s]<=mass(values(k[s]|1<<p))
   vv=u.copy();vv[s]&=~above[p];shallow(nodes[0],k,vv,g)
  elif tag==8:
   shallow(nodes[0],k,[v&~above[p] for v in u],g)
   for s in (0,1):shallow(nodes[1+s],*choose(p,s,k,u),g)
  elif tag==9:shallow(nodes[0],k,u,g)
  elif tag==10:
   for s in (0,1):
    kk,uu=k,u
    for v in data['groups'][g]:kk,uu=choose(v,s,kk,uu)
    shallow(nodes[s],kk,uu,g+1)
  elif tag==16:
   s,row=rec['exact'][p];S=set(row)
   assert S<=values(k[s]) and values(u[s])-values(k[1-s])<=S
   edges=[ps[j] for v in S for j in children[idx[v]]]
   assert set(edges)-S or len(set(edges))<len(edges)
  elif tag==17:
   s,v,r,w,q=t[1:];assert k[s]>>v&1 and k[r]>>w&1 and v!=w and q in children[v] and q in children[w]
  elif tag==18:
   s,v,q=t[1:];assert k[s]>>v&1 and q in children[v] and (not (u[s]>>q&1) or k[1-s]>>q&1)
  else:
   assert tag==20
   s,n,_=rec['partial'][p];K,U,_,_=data['inventories'][n]
   assert set(K)<=values(k[s]) and values(u[s])-values(k[1-s])<=set(U)
 allbits=(1<<len(ps))-1
 shallow(rec['trace'],[0,0],[allbits,allbits],0);print(case,sum(count.values()),'shallow nodes replayed',flush=True)
