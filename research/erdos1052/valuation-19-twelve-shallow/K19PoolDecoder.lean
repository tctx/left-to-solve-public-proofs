import Std

/-! Read the small ordinary-factor rows used to reconstruct inventory labels.
Every row represents p+1 as a smooth part times previously reconstructed
ordinary vertices. The generated list and child graph share their source. -/
namespace K19PoolDecoder

def readVar : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | k+1,n =>
    let x := n%256
    if x<128 then (x,n/256)
    else let (v,r) := readVar k (n/256); (x%128+128*v,r)

def readKids (pool : Array Nat) : Nat → Nat → List Nat × Nat
  | 0,n => ([],n)
  | k+1,n =>
    let (i,s) := readVar 4 n
    let (tail,r) := readKids pool k s
    (pool[i]!::tail,r)

structure Forest where
  values : Array Nat
  kids : Array (List Nat)
deriving Inhabited

def chunk : Nat → Nat → Forest → Forest
  | 0,_,f => f
  | k+1,n,f =>
    let (tag,s) := readVar 4 n
    let (cs,r) := readKids f.values (tag/512) s
    let p := 2^(tag%64)*257^(tag/64%8)*cs.prod-1
    chunk k r ⟨f.values.push p,f.kids.push cs⟩

def decode (chunks : List (Nat × Nat)) : Forest :=
  chunks.foldl (fun f row => chunk row.1 row.2 f) ⟨#[],#[]⟩
end K19PoolDecoder
