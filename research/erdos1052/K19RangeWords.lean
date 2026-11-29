import K19MiddleKernel
import K19PoolDecoder

/-! Represent each sorted interval by its gap from the preceding interval
and its width. All endpoints are exact 48-bit-scaled integers. -/
namespace K19Middle.RangeWords
open K19PoolDecoder

def block : Nat → Nat → Nat → Array (Nat×Nat) → Array (Nat×Nat)
  | 0,_,_,a => a
  | k+1,last,w,a =>
    let (gap,s) := readVar 8 w
    let (width,next) := readVar 8 s
    let lo := last+gap
    let hi := lo+width
    block k hi next (a.push (lo,hi))

def tree (pairs : Array (Nat×Nat)) : Nat → Nat → Nat → Keys
  | 0,start,_ => let h:=pairs[start]!; .leaf h.1 h.2
  | fuel+1,start,n =>
    if n≤1 then let h:=pairs[start]!; .leaf h.1 h.2
    else
      let l := tree pairs fuel start (n/2)
      let r := tree pairs fuel (start+n/2) (n-n/2)
      .node l.lo r.hi l r

def unpack (chunks : List (Nat×Nat×Nat)) :=
  chunks.foldl (fun a z=>block z.1 z.2.1 z.2.2 a) #[]
end K19Middle.RangeWords
