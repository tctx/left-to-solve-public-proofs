import K19PoolDecoder
namespace K19IndexedPow
def residue (n g : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | j+1,k =>
    let r := residue n g j (k/2)
    (r*r*(if k%2=0 then 1 else g))%n
end K19IndexedPow
namespace K19IndexedLucas
open K19IndexedPow K19PoolDecoder
def fromPrior (v : Array Nat) (i : Nat) : Nat := if h : i<v.size then v[i]'h else 2

def factors (v : Array Nat) : Nat → Nat → List Nat × Nat
  | 0,s => ([],s)
  | k+1,s =>
    let (i,s') := readVar 4 s
    let (tail,r) := factors v k s'
    (fromPrior v i :: tail,r)

def valid (n g : Nat) (fac : List Nat) : Bool :=
  decide (n<2^54) && decide (residue n g 54 (n-1)=1) &&
    fac.eraseDups.all (fun q=>decide (residue n g 54 ((n-1)/q)%n≠1%n))

structure Material where
  value : Nat
  witness : Nat
  fac : List Nat
  rest : Nat

def row (v : Array Nat) (s : Nat) : Material :=
  let (t,s') := readVar 4 s
  let (g,s'') := readVar 4 s'
  let (odd,r) := factors v (t/64) s''
  let f := List.replicate (t%64) 2 ++ odd
  ⟨f.prod+1,g,f,r⟩

def run : Nat → Nat → Array Nat → Array Nat × Bool
  | 0,_,v => (v,true)
  | k+1,s,v =>
    let r := row v s
    let (out,ok) := run k r.rest (v.push r.value)
    (out, valid r.value r.witness r.fac && ok)

end K19IndexedLucas
