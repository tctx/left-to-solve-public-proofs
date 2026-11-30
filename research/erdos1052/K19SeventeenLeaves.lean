import K19PrunedInventory
import K19SmoothPrimeRoster

/-! Intersect the smooth roster with the independently pruned ordinary
inventory for the branch containing 1783. -/
namespace K19SeventeenLeaves

def leaves := K19SmoothPrimeRoster.roster.filter (K19PrunedInventory.values.contains ·)
theorem concrete : leaves=[3,7,31,4111,8191,16447,131071,263167,524287,528391,2113567,
    16842751,2147483647,2164293631,4311744511,558396211327,8864946716671] := by decide +kernel

theorem mem {p k j : Nat} (listed : p∈K19PrunedInventory.values) (small : p≤10000000000000)
    (eq : p+1=2^k*257^j) (prime : PrimeRay1783Cut.NoFactor p) : p∈leaves := by
  exact List.mem_filter.mpr ⟨K19SmoothPrimeRoster.covered eq (by omega) prime, by simpa using listed⟩
#print axioms concrete
#print axioms mem
end K19SeventeenLeaves
