import K19SmoothPrimeRoster

namespace K19SmoothPrimeRoster

def band : List Nat := [35737357524991,2269426359468031,9148763526397951]

theorem in_band {p k j : Nat} (shape : p+1=2^k*257^j)
    (lo : 10000000000000<p) (hi : p≤10000000000000000)
    (prime : PrimeRay1783Cut.NoFactor p) : p∈band := by
  have subset : ∀x∈roster,x>10000000000000 → x∈band := by decide +kernel
  exact subset p (covered shape hi prime) lo

#print axioms in_band
end K19SmoothPrimeRoster
