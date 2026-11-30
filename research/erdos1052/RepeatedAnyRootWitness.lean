import RepeatedDivisorCostBundle
import RepeatedTerminalDigitObstruction

namespace RepeatedAnyRootWitness
open Finset BinaryFibreFactorization LargestChildForest
open private RepeatedAbsoluteCensus.terminal_form from RepeatedDivisorCostBundle

/-- Convert a first-digit incompatibility with terminal roots into an
actual ordinary nonterminal root in the canonical forest. -/
theorem of_terminal_product {k d c : ℕ} {T : Finset ℕ} (hk : 1≤k)
    (G : Forest T (fibre (257^(2^k)) d) c) (odd : Odd d)
    (exclude : ∀R : Finset ℕ,(∀p∈R,∃v : ℕ,0<v ∧ p+1=2*257^v) →
      fibre (257^(2^k)) d ≠ ∏p∈R,p) :
    ∃p∈factors T (fibre (257^(2^k)) d),2^(k+1)<p ∧ (children T p).Nonempty := by
  classical
  let b := (257:ℕ)^(2^k)
  have hb : 1<b := Nat.one_lt_pow (by positivity) (by decide)
  have dp : d≠0 := by obtain ⟨w,h⟩:=odd;omega
  have src : fibre b d∣257^(2^k*d)+1 := by
    rw [pow_mul,product_fibres hb odd]
    exact dvd_prod_of_mem (fibre b) (Nat.mem_divisors.mpr ⟨dvd_rfl,dp⟩)
  by_contra none
  apply exclude (factors T (fibre b d)) _ G.root_product
  intro p hp
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  have pr := G.ordinary p mem
  have pd := dv.trans src
  have bound := (RepeatedNonleafRoots.root_size pr.1 pr.2.1 pd).1
  have leaf := Finset.not_nonempty_iff_eq_empty.mp (fun hn => none ⟨p,hp,bound,hn⟩)
  have shape := RepeatedAbsoluteCensus.terminal_form G hk mem leaf pd
  refine ⟨(p+1).factorization 257,?_,shape⟩
  by_contra! zero
  rw [show (p+1).factorization 257=0 by omega,pow_zero,mul_one] at shape
  have strict : 2≤p := pr.1.two_le
  omega
#print axioms of_terminal_product
/-- Every nonbase odd divisor supplies an ordinary root with an ordinary child. -/
theorem nonterminal {k d c : ℕ} {T : Finset ℕ} (hk : 1≤k)
    (G : Forest T (fibre (257^(2^k)) d) c) (odd : Odd d) (hd : 1<d) :
    ∃ p∈factors T (fibre (257^(2^k)) d), 2^(k+1)<p ∧ (children T p).Nonempty :=
  of_terminal_product hk G odd (RepeatedTerminalDigitObstruction.exclude odd hd)
#print axioms nonterminal
end RepeatedAnyRootWitness
