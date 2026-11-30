import K18SupplyBand

namespace K17SupplyBand
abbrev allowed := K18SupplyBand.allowed
def M : Nat := 131072
def choices : List Nat → List (Nat × Nat)
  | [] => [(1,0)]
  | a::tail => let xs := choices tail
               xs ++ (xs.filter (fun x=>a.gcd x.1 == 1)).map (fun x=>(a*x.1,a+x.2))
def bucket (v : Nat) := allowed.filter (fun z=>z%M==v%M)
def good (v : Nat) := (choices (bucket v)).all fun x=> x.2==0 || x.2%257 != 0
set_option maxRecDepth 100000 in
theorem buckets : allowed.all good=true := by decide +kernel
theorem tied : (choices (bucket 1)).all (fun x=>x.2%257 != 128 && x.2%257 != 129)=true := by decide +kernel
theorem base : (bucket 1).all (fun x=>x==1 || ((2*x-1)%89==0 || (2*x-1)%19==0))=true := by decide +kernel
#print axioms buckets
#print axioms tied
#print axioms base
end K17SupplyBand
