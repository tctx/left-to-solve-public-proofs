import PrimeRay1783Cut
import Mathlib.Data.Nat.Prime.Defs

namespace PrimeRay1783Cut

theorem noFactor_of_prime {p : ℕ} (hp : p.Prime) : NoFactor p := by
  intro q lo lt rem
  obtain h|h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero rem)
  · omega
  · omega

/-- Three ascending unary edges above 1783 already reach the stated bound. -/
theorem third_is_large {a b c i j k : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 1783<a) (hb : a<b) (hc : b<c)
    (ea : a+1=2^i*1783) (eb : b+1=2^j*a) (ec : c+1=2^k*b) :
    137952338664954757069483802623 ≤ c := by
  change escape ≤ c
  by_contra! h
  have aIn : a∈core := closed (a:=1783) (by decide) ea ((hb.trans hc).trans h) (noFactor_of_prime pa)
  have bIn := closed aIn eb (hc.trans h) (noFactor_of_prime pb)
  have cIn := closed bIn ec h (noFactor_of_prime pc)
  simp only [core,List.mem_cons,List.not_mem_nil,or_false] at aIn bIn cIn
  omega

#print axioms third_is_large
end PrimeRay1783Cut
