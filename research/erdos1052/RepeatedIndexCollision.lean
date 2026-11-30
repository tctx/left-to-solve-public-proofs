import Official257Layer24Collision
import OriginalRepeatedDivisorAllocation

/-! A checked factor of the binary layer and a repeated ordinary supplier rule out
the corresponding exact valuation of the repeated exponent, for every odd cofactor. -/
namespace RepeatedIndexCollision
open Finset

theorem at_exponent {n E u p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=E*u) (odd : Odd u)
    (prime : p.Prime) (p2 : p≠2) (p257 : p≠257)
    (seed : p∣257^(E)+1)
    (collision : ∀P : Finset ℕ,p∈P → 5∈P →
      (∀q : ℕ,q.Prime → q≠2 → q≠257 → ∀r∈P,q∣r+1 → q∈P) →
      (∀q : ℕ,q.Prime → q≠2 → q≠257 → ∀a∈P,∀b∈P,q∣a+1 → q∣b+1 → a=b) → False) : False := by
  obtain ⟨zp,z2,_⟩ := (rep 257).mpr rfl
  obtain ⟨zd,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨pr,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) z2 simple
  have core (q : ℕ) (qp : q.Prime) (qd : q∣257^(n.factorization 257)) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq qp zp).mp (qp.dvd_of_dvd_pow qd))
  obtain ⟨closed,_,unique,_,_,_,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pr core bal
  have lift : (257:ℕ)^(E)+1∣1+257^(n.factorization 257) := by
    rw [exp,pow_mul,Nat.add_comm 1]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^(E)) 1
  have he : 2≤n.factorization 257 := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp ((rep 257).mpr rfl).2.2
  have bound := Fixed257BinaryExponent.binary_floor hn rep
  have floor : 11≤n.factorization 2 := (by decide : 11≤1208).trans bound
  have five := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2.five_mem pr bal floor he
  exact collision _ (root p prime p2 (by simpa only [mem_singleton] using p257) (seed.trans lift)) five
    (fun q h a b=>closed q h a (by simpa only [mem_singleton] using b))
    (fun q h a b=>unique q h a (by simpa only [mem_singleton] using b))
#print axioms at_exponent
end RepeatedIndexCollision
