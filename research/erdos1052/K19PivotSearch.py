"""Search for a shorter valid fixed-pivot tree using the same frozen cutoff."""
import argparse,json,re
from functools import lru_cache
from pathlib import Path
def parsemap(s):
    ts=iter(re.findall(r'\(n|z|\d+|\)',s)); out={}
    def parse():
        t=next(ts)
        if t=='z':return
        assert t=='(n'
        parse();k=int(next(ts));v=int(next(ts));out[k]=v;parse();assert next(ts)==')'
    parse()
    return out

Q=2**48; WS=2**96; SC=2**112; PAD=2**60; EX=33
def window(a,b):
 return (a*(WS//Q)-PAD,2*Q*WS//(b+EX)-PAD,(b+EX)*(WS//Q)+PAD,2*Q*WS//a+1+PAD)
class Keys:
 def __init__(self,ranges):
  self.ranges=ranges;self.a=ranges[0][0];self.b=ranges[-1][1];self.bounds=window(self.a,self.b)
  i=len(ranges)//2
  self.l=Keys(ranges[:i]) if i else None
  self.r=Keys(ranges[i:]) if i else None
 def rejects(self,m):
  mn,md,nn,nd,u,v=m;l0,l1,h0,h1=self.bounds
  if h0*md<=mn*WS or h1*nd<=nn*WS or u*WS<=l0*SC or v*WS<=l1*SC:return True
  return bool(self.l and self.l.rejects(m) and self.r.rejects(m))


def solve(level,root,width,global_mass=0):
    scale=1<<112
    T=10**level
    capn,capd={11:(T-1,T-26),13:(T-1,T-30)}[level]
    base=scale*capn//capd+1
    data=Path(f'K19Frozen{level}.lean').read_text()
    def row(name):
        return re.search(r'^def '+name+r' : [^\n]*? := (.*)$',data,re.M)[1]
    ps=[int(v) for _,v in re.findall(r'⟨(\d+),(\d+)⟩',row('pool'))]
    ids={v:i for i,v in enumerate(ps)}
    above=parsemap(row('above'));clash=parsemap(row('clash'))
    full=(1<<len(ps))-1
    valid=sum(1<<i for i,p in enumerate(ps) if above.get(p,0)&(1<<i))
    declarations=Path('K19LiteralKeys.lean').read_text().splitlines()
    rows='\n'.join(l for l in declarations if l.startswith(f'private def n{level}_') or l.startswith(f'def keys{level} '))
    ranges=sorted((int(a),int(b)) for a,b in re.findall(r'\(\.leaf (\d+) (\d+)\)',rows))
    keys=Keys(ranges)
    def join(a,b):return a*b//scale+1
    def tree(i,j):
        if j-i==1:
            p=ps[i]
            return 1<<i,join(scale*(T+1)//(T-1)+2,scale*(p+1)//p+2),None,None
        m=(i+j)//2
        a,b=tree(i,m),tree(m,j)
        return a[0]|b[0],join(a[1],b[1]),a,b
    tr=tree(0,len(ps))
    def query(t,m):
        b=t[0]&m
        if not b:return scale
        if b==t[0]:return t[1]
        return join(query(t[2],m),query(t[3],m))
    @lru_cache(maxsize=100000)
    def upper(m):return base*query(tr,m)//scale
    @lru_cache(maxsize=100000)
    def lower(m):
        if not m:return 1,1
        bit=m&-m;p=ps[bit.bit_length()-1]
        a,b=lower(m-bit);return a*(p+1),b*p
    def kids(st,i):
        a,b,c,d=st;p=ps[i];x=above[p];y=clash.get(p,0);bit=1<<i
        return [(a&~x,b&~x,c,d),(a&~y,b&~(x|y),c|bit,d),(a&~(x|y),b&~y,c,d|bit)]
    @lru_cache(maxsize=100000)
    def end(st):
        a,b,c,d=st
        if c&~a:return 'f'
        if d&~b:return 'g'
        if global_mass:
            mn,md=lower(c|d)
            if mn>=2*md:return 'H'
            if upper(a|b)*(1<<80) <= scale*(2*(1<<80)-3):return 'L'
        if keys.rejects((*lower(c),*lower(d),upper(a),upper(b))):return 'c'
        return ''
    st=(full,full,0,0)
    for j,group in enumerate(((3,5,19),(7,223,1783),(31,991),(4111,))):
        for p in group:st=kids(st,ids[p])[1+((root>>(3-j))&1)]
    def choices(st, w):
        a,b,c,d=st
        m=(a|b)&~(c|d)&valid
        for _ in range(w):
            if not m:return
            bit=m&-m;m-=bit
            i=bit.bit_length()-1
            yield i,kids(st,i)
    @lru_cache(maxsize=100000)
    def bounded(st, budget):
        term=end(st)
        if term:return 0,term
        if not budget:return None
        winner=None
        for i,children in choices(st,abs(width)):
            needed=sum(not end(x) for x in children)
            if needed>=budget:continue
            cost=1;proof=[]
            for j,child in enumerate(children):
                reserve=sum(not end(x) for x in children[j+1:])
                got=bounded(child,budget-cost-reserve)
                if got is None:break
                used,out=got;cost+=used;proof.append(out)
            else:
                winner=cost,[ps[i],*proof]
                if cost==1:break
                budget=cost-1
        return winner
    def improve(st):
        term=end(st)
        if term:return 0,term
        i,children=next(choices(st,1))
        base=[improve(child) for child in children]
        cost=1+sum(x for x,_ in base)
        if cost>1:
            better=bounded(st,min(4,cost-1))
            if better:return better
        return cost,[ps[i],*(t for _,t in base)]
    count=0
    def walk(st):
        nonlocal count
        count+=1
        term=end(st)
        if term:return term
        a,b,c,d=st
        candidates=((a|b)&~(c|d))&valid
        best=None
        for _ in range(width):
            if not candidates:break
            bit=candidates&-candidates;candidates-=bit;i=bit.bit_length()-1
            children=kids(st,i)
            score=sum(bool(end(child)) for child in children) if width>1 else 0
            if best is None or score>best[0]:best=score,i,children
            if score==3:break
        if best is None:raise ValueError(('unresolved',st))
        return [ps[best[1]],*(walk(child) for child in best[2])]
    if width<0:
        splits,cert=improve(st)
        count=3*splits+1
    else:
        cert=walk(st)
    path=Path(f'K19Pivot{level}R{root}W{width}'+('Global' if global_mass else '')+'.json')
    path.write_text(json.dumps(cert,separators=(',',':')))
    print(level,root,width,count,path.stat().st_size,flush=True)
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("level", type=int, choices=(11, 13), help="Decimal exponent of the cutoff")
    parser.add_argument("root", type=int, choices=range(16), metavar="0..15", help="Compulsory group placement")
    parser.add_argument("width", type=int, help="1 reproduces the first-pivot baseline. -5 tries five alternatives in subtrees of up to four splits, retaining only improvements.")
    parser.add_argument("global_mass", nargs="?", type=int, choices=(0, 1), default=0,
                        help="Experimental whole-product cuts require an additional soundness theorem.")
    args = parser.parse_args()
    if not args.width:
        parser.error("width must be nonzero")
    solve(args.level, args.root, args.width, args.global_mass)
